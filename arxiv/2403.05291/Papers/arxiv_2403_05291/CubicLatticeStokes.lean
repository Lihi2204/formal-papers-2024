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

public import Papers.arxiv_2403_05291.CubicLatticeGeometry
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Cubic Lattice Stokes Reduction for Three-Dimensional Winding Number

Geometric Stokes reductions on the periodic 3D cubic lattice (`arXiv:2403.05291v3`, Section II,
Eqs. (13)–(14)):
1. Periodic differential forms `IsPeriodicForm3`, cube domains `cubeDomain`, plaquette domains
   `plaquetteDomain`, plaquette surface integrals `plaquetteIntegral`, boundary line integrals
   `plaquetteBoundaryIntegral`, edge line integrals `edgeLineIntegral`, and plaquette Stokes
   theorem `plaquetteIntegral_extDeriv`.
2. Continuum cube-to-plaquette (`windingNumber_eq_sum_plaquette_diff_B`, Eq. (13)) and
   plaquette-to-loop (`windingNumber_eq_sum_plaquette_loop_alpha`, Eq. (14)) reductions.
3. Global 3-torus box integral decomposition `integral_boxSet3_eq_sum_cubeDomain`, torus-box
   Stokes reduction `windingNumber_torusBox_eq_sum_plaquette_loop_alpha`, and unconditional
   non-vacuity witness `nonvacuity_windingNumber_eq_sum_plaquette_loop_alpha`.
-/

public section

open MeasureTheory Set
open scoped Real

namespace Papers.arxiv_2403_05291

/-! ### 4. Lattice Domains, Periodicity, and Continuum Reduction Theorems (Eqs. (13)–(14)) -/

/-- Periodicity of a differential form on `ℝ³` under `(Lx, Ly, Lz)` lattice translations. -/
def IsPeriodicForm3 {α : Type*} (Lx Ly Lz : ℕ) (ω : (ℝ × ℝ × ℝ) → α) : Prop :=
  (∀ x y z : ℝ, ω (x + Lx, y, z) = ω (x, y, z)) ∧
  (∀ x y z : ℝ, ω (x, y + Ly, z) = ω (x, y, z)) ∧
  (∀ x y z : ℝ, ω (x, y, z + Lz) = ω (x, y, z))

theorem isPeriodicForm3_def {α : Type*} (Lx Ly Lz : ℕ) (ω : (ℝ × ℝ × ℝ) → α) :
    IsPeriodicForm3 Lx Ly Lz ω = ((∀ x y z : ℝ, ω (x + Lx, y, z) = ω (x, y, z)) ∧
      (∀ x y z : ℝ, ω (x, y + Ly, z) = ω (x, y, z)) ∧
      (∀ x y z : ℝ, ω (x, y, z + Lz) = ω (x, y, z))) := by rfl

@[simp] theorem isPeriodicForm3_iff {α : Type*} {Lx Ly Lz : ℕ} {ω : (ℝ × ℝ × ℝ) → α} :
    IsPeriodicForm3 Lx Ly Lz ω ↔ (∀ x y z : ℝ, ω (x + Lx, y, z) = ω (x, y, z)) ∧
      (∀ x y z : ℝ, ω (x, y + Ly, z) = ω (x, y, z)) ∧
      (∀ x y z : ℝ, ω (x, y, z + Lz) = ω (x, y, z)) := by rfl

/-- Unit Euclidean cube `[i, i + 1] × [j, j + 1] × [k, k + 1] ⊆ ℝ³` of `c = (i, j, k)`. -/
def cubeDomain {Lx Ly Lz : ℕ} (c : LatticeVertex Lx Ly Lz) : Set (ℝ × ℝ × ℝ) :=
  boxSet3 (c.1.val : ℝ) ((c.1.val : ℝ) + 1) (c.2.1.val : ℝ) ((c.2.1.val : ℝ) + 1)
    (c.2.2.val : ℝ) ((c.2.2.val : ℝ) + 1)

theorem cubeDomain_def {Lx Ly Lz : ℕ} (c : LatticeVertex Lx Ly Lz) :
    cubeDomain c = boxSet3 (c.1.val : ℝ) ((c.1.val : ℝ) + 1) (c.2.1.val : ℝ)
      ((c.2.1.val : ℝ) + 1) (c.2.2.val : ℝ) ((c.2.2.val : ℝ) + 1) := by rfl

/-- Closed Euclidean unit square in `ℝ³` associated with plaquette `p = (dir, (i, j, k))`. -/
def plaquetteDomain {Lx Ly Lz : ℕ} (p : LatticePlaquette Lx Ly Lz) : Set (ℝ × ℝ × ℝ) :=
  match p.1 with
  | 0 => {(p.2.1.val : ℝ)} ×ˢ Icc (p.2.2.1.val : ℝ) ((p.2.2.1.val : ℝ) + 1) ×ˢ
      Icc (p.2.2.2.val : ℝ) ((p.2.2.2.val : ℝ) + 1)
  | 1 => Icc (p.2.1.val : ℝ) ((p.2.1.val : ℝ) + 1) ×ˢ {(p.2.2.1.val : ℝ)} ×ˢ
      Icc (p.2.2.2.val : ℝ) ((p.2.2.2.val : ℝ) + 1)
  | 2 => Icc (p.2.1.val : ℝ) ((p.2.1.val : ℝ) + 1) ×ˢ
      Icc (p.2.2.1.val : ℝ) ((p.2.2.1.val : ℝ) + 1) ×ˢ {(p.2.2.2.val : ℝ)}

theorem plaquetteDomain_def {Lx Ly Lz : ℕ} (p : LatticePlaquette Lx Ly Lz) :
    plaquetteDomain p = match p.1 with
      | 0 => {(p.2.1.val : ℝ)} ×ˢ Icc (p.2.2.1.val : ℝ) ((p.2.2.1.val : ℝ) + 1) ×ˢ
          Icc (p.2.2.2.val : ℝ) ((p.2.2.2.val : ℝ) + 1)
      | 1 => Icc (p.2.1.val : ℝ) ((p.2.1.val : ℝ) + 1) ×ˢ {(p.2.2.1.val : ℝ)} ×ˢ
          Icc (p.2.2.2.val : ℝ) ((p.2.2.2.val : ℝ) + 1)
      | 2 => Icc (p.2.1.val : ℝ) ((p.2.1.val : ℝ) + 1) ×ˢ
          Icc (p.2.2.1.val : ℝ) ((p.2.2.1.val : ℝ) + 1) ×ˢ {(p.2.2.2.val : ℝ)} := by rfl

@[simp] theorem plaquetteDomain_zero {Lx Ly Lz : ℕ} (v : LatticeVertex Lx Ly Lz) :
    plaquetteDomain (0, v) = {(v.1.val : ℝ)} ×ˢ Icc (v.2.1.val : ℝ) ((v.2.1.val : ℝ) + 1) ×ˢ
      Icc (v.2.2.val : ℝ) ((v.2.2.val : ℝ) + 1) := by rfl
@[simp] theorem plaquetteDomain_one {Lx Ly Lz : ℕ} (v : LatticeVertex Lx Ly Lz) :
    plaquetteDomain (1, v) = Icc (v.1.val : ℝ) ((v.1.val : ℝ) + 1) ×ˢ {(v.2.1.val : ℝ)} ×ˢ
      Icc (v.2.2.val : ℝ) ((v.2.2.val : ℝ) + 1) := by rfl
@[simp] theorem plaquetteDomain_two {Lx Ly Lz : ℕ} (v : LatticeVertex Lx Ly Lz) :
    plaquetteDomain (2, v) = Icc (v.1.val : ℝ) ((v.1.val : ℝ) + 1) ×ˢ
      Icc (v.2.1.val : ℝ) ((v.2.1.val : ℝ) + 1) ×ˢ {(v.2.2.val : ℝ)} := by rfl

/-- Oriented surface integral `∫_p β` of a 2-form `β` over plaquette `p`. -/
noncomputable def plaquetteIntegral {Lx Ly Lz : ℕ} (p : LatticePlaquette Lx Ly Lz)
    (β : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ)) : ℂ :=
  match p.1 with
  | 0 => faceIntegralYZ β (p.2.1.val : ℝ) (p.2.2.1.val : ℝ) ((p.2.2.1.val : ℝ) + 1)
      (p.2.2.2.val : ℝ) ((p.2.2.2.val : ℝ) + 1)
  | 1 => faceIntegralZX β (p.2.2.1.val : ℝ) (p.2.2.2.val : ℝ) ((p.2.2.2.val : ℝ) + 1)
      (p.2.1.val : ℝ) ((p.2.1.val : ℝ) + 1)
  | 2 => faceIntegralXY β (p.2.2.2.val : ℝ) (p.2.1.val : ℝ) ((p.2.1.val : ℝ) + 1)
      (p.2.2.1.val : ℝ) ((p.2.2.1.val : ℝ) + 1)

theorem plaquetteIntegral_def {Lx Ly Lz : ℕ} (p : LatticePlaquette Lx Ly Lz)
    (β : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ)) :
    plaquetteIntegral p β = match p.1 with
      | 0 => faceIntegralYZ β (p.2.1.val : ℝ) (p.2.2.1.val : ℝ) ((p.2.2.1.val : ℝ) + 1)
          (p.2.2.2.val : ℝ) ((p.2.2.2.val : ℝ) + 1)
      | 1 => faceIntegralZX β (p.2.2.1.val : ℝ) (p.2.2.2.val : ℝ) ((p.2.2.2.val : ℝ) + 1)
          (p.2.1.val : ℝ) ((p.2.1.val : ℝ) + 1)
      | 2 => faceIntegralXY β (p.2.2.2.val : ℝ) (p.2.1.val : ℝ) ((p.2.1.val : ℝ) + 1)
          (p.2.2.1.val : ℝ) ((p.2.2.1.val : ℝ) + 1) := by rfl

@[simp] theorem plaquetteIntegral_zero {Lx Ly Lz : ℕ} (v : LatticeVertex Lx Ly Lz)
    (β : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ)) :
    plaquetteIntegral (0, v) β = faceIntegralYZ β (v.1.val : ℝ) (v.2.1.val : ℝ)
      ((v.2.1.val : ℝ) + 1) (v.2.2.val : ℝ) ((v.2.2.val : ℝ) + 1) := by rfl
@[simp] theorem plaquetteIntegral_one {Lx Ly Lz : ℕ} (v : LatticeVertex Lx Ly Lz)
    (β : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ)) :
    plaquetteIntegral (1, v) β = faceIntegralZX β (v.2.1.val : ℝ) (v.2.2.val : ℝ)
      ((v.2.2.val : ℝ) + 1) (v.1.val : ℝ) ((v.1.val : ℝ) + 1) := by rfl
@[simp] theorem plaquetteIntegral_two {Lx Ly Lz : ℕ} (v : LatticeVertex Lx Ly Lz)
    (β : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ)) :
    plaquetteIntegral (2, v) β = faceIntegralXY β (v.2.2.val : ℝ) (v.1.val : ℝ)
      ((v.1.val : ℝ) + 1) (v.2.1.val : ℝ) ((v.2.1.val : ℝ) + 1) := by rfl

/-- Cyclic boundary line integral `∮_{∂p} α` around plaquette `p` (`v₀ → v₁ → v₂ → v₃ → v₀`). -/
noncomputable def plaquetteBoundaryIntegral {Lx Ly Lz : ℕ} (p : LatticePlaquette Lx Ly Lz)
    (α : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℂ)) : ℂ :=
  match p.1 with
  | 0 => boundaryIntegralYZ α (p.2.1.val : ℝ) (p.2.2.1.val : ℝ) ((p.2.2.1.val : ℝ) + 1)
      (p.2.2.2.val : ℝ) ((p.2.2.2.val : ℝ) + 1)
  | 1 => boundaryIntegralZX α (p.2.2.1.val : ℝ) (p.2.2.2.val : ℝ) ((p.2.2.2.val : ℝ) + 1)
      (p.2.1.val : ℝ) ((p.2.1.val : ℝ) + 1)
  | 2 => boundaryIntegralXY α (p.2.2.2.val : ℝ) (p.2.1.val : ℝ) ((p.2.1.val : ℝ) + 1)
      (p.2.2.1.val : ℝ) ((p.2.2.1.val : ℝ) + 1)

theorem plaquetteBoundaryIntegral_def {Lx Ly Lz : ℕ} (p : LatticePlaquette Lx Ly Lz)
    (α : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℂ)) :
    plaquetteBoundaryIntegral p α = match p.1 with
      | 0 => boundaryIntegralYZ α (p.2.1.val : ℝ) (p.2.2.1.val : ℝ) ((p.2.2.1.val : ℝ) + 1)
          (p.2.2.2.val : ℝ) ((p.2.2.2.val : ℝ) + 1)
      | 1 => boundaryIntegralZX α (p.2.2.1.val : ℝ) (p.2.2.2.val : ℝ) ((p.2.2.2.val : ℝ) + 1)
          (p.2.1.val : ℝ) ((p.2.1.val : ℝ) + 1)
      | 2 => boundaryIntegralXY α (p.2.2.2.val : ℝ) (p.2.1.val : ℝ) ((p.2.1.val : ℝ) + 1)
          (p.2.2.1.val : ℝ) ((p.2.2.1.val : ℝ) + 1) := by rfl

@[simp] theorem plaquetteBoundaryIntegral_zero {Lx Ly Lz : ℕ} (v : LatticeVertex Lx Ly Lz)
    (α : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℂ)) :
    plaquetteBoundaryIntegral (0, v) α = boundaryIntegralYZ α (v.1.val : ℝ) (v.2.1.val : ℝ)
      ((v.2.1.val : ℝ) + 1) (v.2.2.val : ℝ) ((v.2.2.val : ℝ) + 1) := by rfl
@[simp] theorem plaquetteBoundaryIntegral_one {Lx Ly Lz : ℕ} (v : LatticeVertex Lx Ly Lz)
    (α : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℂ)) :
    plaquetteBoundaryIntegral (1, v) α = boundaryIntegralZX α (v.2.1.val : ℝ) (v.2.2.val : ℝ)
      ((v.2.2.val : ℝ) + 1) (v.1.val : ℝ) ((v.1.val : ℝ) + 1) := by rfl
@[simp] theorem plaquetteBoundaryIntegral_two {Lx Ly Lz : ℕ} (v : LatticeVertex Lx Ly Lz)
    (α : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℂ)) :
    plaquetteBoundaryIntegral (2, v) α = boundaryIntegralXY α (v.2.2.val : ℝ) (v.1.val : ℝ)
      ((v.1.val : ℝ) + 1) (v.2.1.val : ℝ) ((v.2.1.val : ℝ) + 1) := by rfl

/-- Line integral of a 1-form `α` along a canonical directed lattice edge `e`. -/
noncomputable def edgeLineIntegral {Lx Ly Lz : ℕ} (e : LatticeEdge Lx Ly Lz)
    (α : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℂ)) : ℂ :=
  match e.1 with
  | 0 => lineIntegralX α (e.2.2.1.val : ℝ) (e.2.2.2.val : ℝ) (e.2.1.val : ℝ)
      ((e.2.1.val : ℝ) + 1)
  | 1 => lineIntegralY α (e.2.1.val : ℝ) (e.2.2.2.val : ℝ) (e.2.2.1.val : ℝ)
      ((e.2.2.1.val : ℝ) + 1)
  | 2 => lineIntegralZ α (e.2.1.val : ℝ) (e.2.2.1.val : ℝ) (e.2.2.2.val : ℝ)
      ((e.2.2.2.val : ℝ) + 1)

theorem edgeLineIntegral_def {Lx Ly Lz : ℕ} (e : LatticeEdge Lx Ly Lz)
    (α : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℂ)) :
    edgeLineIntegral e α = match e.1 with
      | 0 => lineIntegralX α (e.2.2.1.val : ℝ) (e.2.2.2.val : ℝ) (e.2.1.val : ℝ)
          ((e.2.1.val : ℝ) + 1)
      | 1 => lineIntegralY α (e.2.1.val : ℝ) (e.2.2.2.val : ℝ) (e.2.2.1.val : ℝ)
          ((e.2.2.1.val : ℝ) + 1)
      | 2 => lineIntegralZ α (e.2.1.val : ℝ) (e.2.2.1.val : ℝ) (e.2.2.2.val : ℝ)
          ((e.2.2.2.val : ℝ) + 1) := by rfl

@[simp] theorem edgeLineIntegral_zero {Lx Ly Lz : ℕ} (v : LatticeVertex Lx Ly Lz)
    (α : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℂ)) :
    edgeLineIntegral (0, v) α = lineIntegralX α (v.2.1.val : ℝ) (v.2.2.val : ℝ)
      (v.1.val : ℝ) ((v.1.val : ℝ) + 1) := by rfl
@[simp] theorem edgeLineIntegral_one {Lx Ly Lz : ℕ} (v : LatticeVertex Lx Ly Lz)
    (α : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℂ)) :
    edgeLineIntegral (1, v) α = lineIntegralY α (v.1.val : ℝ) (v.2.2.val : ℝ)
      (v.2.1.val : ℝ) ((v.2.1.val : ℝ) + 1) := by rfl
@[simp] theorem edgeLineIntegral_two {Lx Ly Lz : ℕ} (v : LatticeVertex Lx Ly Lz)
    (α : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℂ)) :
    edgeLineIntegral (2, v) α = lineIntegralZ α (v.1.val : ℝ) (v.2.1.val : ℝ)
      (v.2.2.val : ℝ) ((v.2.2.val : ℝ) + 1) := by rfl

/-- **Plaquette Stokes theorem**: for any `C¹` 1-form `α` on `plaquetteDomain p`,
`∫_p dα = ∮_{∂p} α`. -/
theorem plaquetteIntegral_extDeriv {Lx Ly Lz : ℕ} (p : LatticePlaquette Lx Ly Lz)
    {α : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℂ)}
    (hα : ∀ q ∈ plaquetteDomain p, ContDiffAt ℝ 1 α q) :
    plaquetteIntegral p (extDeriv α) = plaquetteBoundaryIntegral p α := by
  rcases p with ⟨dir, i, j, k⟩
  fin_cases dir
  · exact faceIntegralYZ_extDeriv (by linarith) (by linarith)
      fun q hq ↦ hα (i.val, q.1, q.2) ⟨rfl, ⟨hq.1.1, hq.2.1⟩, ⟨hq.1.2, hq.2.2⟩⟩
  · exact faceIntegralZX_extDeriv (by linarith) (by linarith)
      fun q hq ↦ hα (q.2, j.val, q.1) ⟨⟨hq.1.2, hq.2.2⟩, rfl, ⟨hq.1.1, hq.2.1⟩⟩
  · exact faceIntegralXY_extDeriv (by linarith) (by linarith)
      fun q hq ↦ hα (q.1, q.2, k.val) ⟨⟨hq.1.1, hq.2.1⟩, ⟨hq.1.2, hq.2.2⟩, rfl⟩

private theorem fin_add_one_val_eq {n : ℕ} [NeZero n] (i : Fin n) :
    ((i + 1).val : ℝ) = (i.val : ℝ) + 1 ∨ ((i + 1).val : ℝ) + n = (i.val : ℝ) + 1 := by
  have h1 : (1 : Fin n).val = 1 % n := Fin.val_one' n
  rw [Fin.val_add, h1]
  by_cases hn1 : n = 1
  · subst hn1; simp [Fin.eq_zero i]
  · have hmod : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    by_cases hlt : i.val + 1 < n
    · left; rw [Nat.mod_eq_of_lt hlt]; push_cast; ring
    · right
      have heqN : i.val + 1 = n := Nat.le_antisymm i.isLt (Nat.not_lt.mp hlt)
      have heq : (i.val : ℝ) + 1 = (n : ℝ) := by exact_mod_cast heqN
      rw [heqN, Nat.mod_self]; simp; linarith

private theorem faceIntegral_pos_eq_plaquette {Lx Ly Lz : ℕ} [NeZero Lx] [NeZero Ly] [NeZero Lz]
    {β : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ)}
    (hper : IsPeriodicForm3 Lx Ly Lz β) (c : LatticeVertex Lx Ly Lz) :
    faceIntegralYZ β ((c.1.val : ℝ) + 1) (c.2.1.val : ℝ) ((c.2.1.val : ℝ) + 1)
        (c.2.2.val : ℝ) ((c.2.2.val : ℝ) + 1) = plaquetteIntegral (0, stepPos 0 c) β ∧
      faceIntegralZX β ((c.2.1.val : ℝ) + 1) (c.2.2.val : ℝ) ((c.2.2.val : ℝ) + 1)
        (c.1.val : ℝ) ((c.1.val : ℝ) + 1) = plaquetteIntegral (1, stepPos 1 c) β ∧
      faceIntegralXY β ((c.2.2.val : ℝ) + 1) (c.1.val : ℝ) ((c.1.val : ℝ) + 1)
        (c.2.1.val : ℝ) ((c.2.1.val : ℝ) + 1) = plaquetteIntegral (2, stepPos 2 c) β := by
  refine ⟨?_, ?_, ?_⟩
  · rcases fin_add_one_val_eq c.1 with h | h
    · simp [plaquetteIntegral, h]
    · simp only [plaquetteIntegral, stepPos_zero, faceIntegralYZ_def]
      congr 1; ext ⟨y, z⟩; rw [← h, hper.1]
  · rcases fin_add_one_val_eq c.2.1 with h | h
    · simp [plaquetteIntegral, h]
    · simp only [plaquetteIntegral, stepPos_one, faceIntegralZX_def]
      congr 1; ext ⟨z, x⟩; rw [← h, hper.2.1]
  · rcases fin_add_one_val_eq c.2.2 with h | h
    · simp [plaquetteIntegral, h]
    · simp only [plaquetteIntegral, stepPos_two, faceIntegralXY_def]
      congr 1; ext ⟨x, y⟩; rw [← h, hper.2.2]

private theorem sum_plaquetteIntegral_sub {Lx Ly Lz : ℕ} (p : LatticePlaquette Lx Ly Lz)
    {β₁ β₂ : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ)}
    (hβ₁ : ∀ q ∈ plaquetteDomain p, ContinuousAt β₁ q)
    (hβ₂ : ∀ q ∈ plaquetteDomain p, ContinuousAt β₂ q) :
    plaquetteIntegral p (β₁ - β₂) = plaquetteIntegral p β₁ - plaquetteIntegral p β₂ := by
  have hint_plane {a₁ b₁ a₂ b₂ : ℝ} (φ : ℝ × ℝ → ℝ × ℝ × ℝ) (hφ : Continuous φ)
      (v w : ℝ × ℝ × ℝ) (β : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ))
      (hβ : ∀ q ∈ Icc (a₁, a₂) (b₁, b₂), ContinuousAt β (φ q)) :
      IntegrableOn (fun q : ℝ × ℝ ↦ β (φ q) ![v, w]) (Icc (a₁, a₂) (b₁, b₂)) :=
    ContinuousOn.integrableOn_compact isCompact_Icc fun q hq ↦
      (ContinuousAt.comp (g := fun y ↦ y ![v, w]) (f := fun r : ℝ × ℝ ↦ β (φ r))
        (ContinuousAlternatingMap.apply ℝ (ℝ × ℝ × ℝ) ℂ ![v, w]).continuous.continuousAt
        (ContinuousAt.comp (g := β) (f := φ) (hβ q hq) hφ.continuousAt)).continuousWithinAt
  rcases p with ⟨dir, i, j, k⟩
  rw [plaquetteIntegral_def, plaquetteIntegral_def, plaquetteIntegral_def]
  fin_cases dir
  · rw [faceIntegralYZ_def, faceIntegralYZ_def, faceIntegralYZ_def]
    exact integral_sub
      (hint_plane _ (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)) _ _ β₁
        fun q hq ↦ hβ₁ _ ⟨rfl, ⟨hq.1.1, hq.2.1⟩, ⟨hq.1.2, hq.2.2⟩⟩)
      (hint_plane _ (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)) _ _ β₂
        fun q hq ↦ hβ₂ _ ⟨rfl, ⟨hq.1.1, hq.2.1⟩, ⟨hq.1.2, hq.2.2⟩⟩)
  · rw [faceIntegralZX_def, faceIntegralZX_def, faceIntegralZX_def]
    exact integral_sub
      (hint_plane _ (continuous_snd.prodMk (continuous_const.prodMk continuous_fst)) _ _ β₁
        fun q hq ↦ hβ₁ _ ⟨⟨hq.1.2, hq.2.2⟩, rfl, ⟨hq.1.1, hq.2.1⟩⟩)
      (hint_plane _ (continuous_snd.prodMk (continuous_const.prodMk continuous_fst)) _ _ β₂
        fun q hq ↦ hβ₂ _ ⟨⟨hq.1.2, hq.2.2⟩, rfl, ⟨hq.1.1, hq.2.1⟩⟩)
  · rw [faceIntegralXY_def, faceIntegralXY_def, faceIntegralXY_def]
    exact integral_sub
      (hint_plane _ (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)) _ _ β₁
        fun q hq ↦ hβ₁ _ ⟨⟨hq.1.1, hq.2.1⟩, ⟨hq.1.2, hq.2.2⟩, rfl⟩)
      (hint_plane _ (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)) _ _ β₂
        fun q hq ↦ hβ₂ _ ⟨⟨hq.1.1, hq.2.1⟩, ⟨hq.1.2, hq.2.2⟩, rfl⟩)

private theorem continuousAt_plaquette_cubes {Lx Ly Lz : ℕ} [NeZero Lx] [NeZero Ly] [NeZero Lz]
    {B : LatticeVertex Lx Ly Lz → (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ)}
    (hB_diff : ∀ c, ∀ q ∈ cubeDomain c, ContDiffAt ℝ 1 (B c) q)
    (hB_per : ∀ c, IsPeriodicForm3 Lx Ly Lz (B c))
    (p : LatticePlaquette Lx Ly Lz) {q : ℝ × ℝ × ℝ} (hq : q ∈ plaquetteDomain p) :
    ContinuousAt (B (plaquetteNegCube p)) q ∧ ContinuousAt (B (plaquettePosCube p)) q := by
  refine ⟨?_, ?_⟩
  · rcases p with ⟨dir, i, j, k⟩
    rw [plaquetteNegCube_apply, stepNeg_def]
    fin_cases dir
    · dsimp only
      rcases fin_add_one_val_eq (i - 1) with h | h <;> simp only [sub_add_cancel] at h
      · refine (hB_diff _ q ?_).continuousAt
        rcases q with ⟨x, y, z⟩
        simp only [plaquetteDomain, cubeDomain, boxSet3_def,
          mem_prod, mem_singleton_iff, mem_Icc] at hq ⊢
        rcases hq with ⟨rfl, hy, hz⟩; exact ⟨⟨by linarith, by linarith⟩, hy, hz⟩
      · have hmem : (q.1 + Lx, q.2.1, q.2.2) ∈ cubeDomain (i - 1, j, k) := by
          rcases q with ⟨x, y, z⟩
          simp only [plaquetteDomain, cubeDomain, boxSet3_def,
            mem_prod, mem_singleton_iff, mem_Icc] at hq ⊢
          rcases hq with ⟨rfl, hy, hz⟩; exact ⟨⟨by linarith, by linarith⟩, hy, hz⟩
        have hcont := ContinuousAt.comp (g := B (i - 1, j, k))
          (f := fun r : ℝ × ℝ × ℝ ↦ (r.1 + Lx, r.2.1, r.2.2)) (hB_diff _ _ hmem).continuousAt
          ((continuous_fst.add continuous_const).prodMk
            (continuous_snd.fst.prodMk continuous_snd.snd)).continuousAt
        have heq : (fun r : ℝ × ℝ × ℝ ↦ B (i - 1, j, k) (r.1 + Lx, r.2.1, r.2.2)) =
            B (i - 1, j, k) := funext fun r ↦ (hB_per _).1 r.1 r.2.1 r.2.2
        rwa [Function.comp_def, heq] at hcont
    · dsimp only
      rcases fin_add_one_val_eq (j - 1) with h | h <;> simp only [sub_add_cancel] at h
      · refine (hB_diff _ q ?_).continuousAt
        rcases q with ⟨x, y, z⟩
        simp only [plaquetteDomain, cubeDomain, boxSet3_def,
          mem_prod, mem_singleton_iff, mem_Icc] at hq ⊢
        rcases hq with ⟨hx, rfl, hz⟩; exact ⟨hx, ⟨by linarith, by linarith⟩, hz⟩
      · have hmem : (q.1, q.2.1 + Ly, q.2.2) ∈ cubeDomain (i, j - 1, k) := by
          rcases q with ⟨x, y, z⟩
          simp only [plaquetteDomain, cubeDomain, boxSet3_def,
            mem_prod, mem_singleton_iff, mem_Icc] at hq ⊢
          rcases hq with ⟨hx, rfl, hz⟩; exact ⟨hx, ⟨by linarith, by linarith⟩, hz⟩
        have hcont := ContinuousAt.comp (g := B (i, j - 1, k))
          (f := fun r : ℝ × ℝ × ℝ ↦ (r.1, r.2.1 + Ly, r.2.2)) (hB_diff _ _ hmem).continuousAt
          (continuous_fst.prodMk
            ((continuous_snd.fst.add continuous_const).prodMk continuous_snd.snd)).continuousAt
        have heq : (fun r : ℝ × ℝ × ℝ ↦ B (i, j - 1, k) (r.1, r.2.1 + Ly, r.2.2)) =
            B (i, j - 1, k) := funext fun r ↦ (hB_per _).2.1 r.1 r.2.1 r.2.2
        rwa [Function.comp_def, heq] at hcont
    · dsimp only
      rcases fin_add_one_val_eq (k - 1) with h | h <;> simp only [sub_add_cancel] at h
      · refine (hB_diff _ q ?_).continuousAt
        rcases q with ⟨x, y, z⟩
        simp only [plaquetteDomain, cubeDomain, boxSet3_def,
          mem_prod, mem_singleton_iff, mem_Icc] at hq ⊢
        rcases hq with ⟨hx, hy, rfl⟩; exact ⟨hx, hy, ⟨by linarith, by linarith⟩⟩
      · have hmem : (q.1, q.2.1, q.2.2 + Lz) ∈ cubeDomain (i, j, k - 1) := by
          rcases q with ⟨x, y, z⟩
          simp only [plaquetteDomain, cubeDomain, boxSet3_def,
            mem_prod, mem_singleton_iff, mem_Icc] at hq ⊢
          rcases hq with ⟨hx, hy, rfl⟩; exact ⟨hx, hy, ⟨by linarith, by linarith⟩⟩
        have hcont := ContinuousAt.comp (g := B (i, j, k - 1))
          (f := fun r : ℝ × ℝ × ℝ ↦ (r.1, r.2.1, r.2.2 + Lz)) (hB_diff _ _ hmem).continuousAt
          (continuous_fst.prodMk
            (continuous_snd.fst.prodMk (continuous_snd.snd.add continuous_const))).continuousAt
        have heq : (fun r : ℝ × ℝ × ℝ ↦ B (i, j, k - 1) (r.1, r.2.1, r.2.2 + Lz)) =
            B (i, j, k - 1) := funext fun r ↦ (hB_per _).2.2 r.1 r.2.1 r.2.2
        rwa [Function.comp_def, heq] at hcont
  · refine (hB_diff _ q ?_).continuousAt
    rcases p with ⟨dir, i, j, k⟩; rcases q with ⟨x, y, z⟩
    rw [plaquettePosCube_apply, cubeDomain_def, boxSet3_def]
    rw [plaquetteDomain_def] at hq
    fin_cases dir <;>
      simp only [mem_prod, mem_singleton_iff, mem_Icc] at hq ⊢
    · rcases hq with ⟨rfl, hy, hz⟩; exact ⟨⟨le_rfl, by linarith⟩, hy, hz⟩
    · rcases hq with ⟨hx, rfl, hz⟩; exact ⟨hx, ⟨le_rfl, by linarith⟩, hz⟩
    · rcases hq with ⟨hx, hy, rfl⟩; exact ⟨hx, hy, ⟨le_rfl, by linarith⟩⟩

/-- **Continuum cube-to-plaquette reduction (Eq. (13))**: if `H = dB_c` on each cube `c` of a
periodic cubic lattice and each `B_c` is periodic and `C¹` on `c`, then
`(2π)⁻¹ ∑_c ∫_c H = (2π)⁻¹ ∑_p ∫_p (B_{c⁻(p)} - B_{c⁺(p)})`. -/
theorem windingNumber_eq_sum_plaquette_diff_B
    {Lx Ly Lz : ℕ} [NeZero Lx] [NeZero Ly] [NeZero Lz]
    {H : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 3]→L[ℝ] ℂ)}
    {B : LatticeVertex Lx Ly Lz → (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ)}
    (hB_diff : ∀ c, ∀ p ∈ cubeDomain c, ContDiffAt ℝ 1 (B c) p)
    (hB_per : ∀ c, IsPeriodicForm3 Lx Ly Lz (B c))
    (hH : ∀ c, ∀ p ∈ cubeDomain c, H p = extDeriv (B c) p) :
    ((1 : ℂ) / (2 * Real.pi)) *
        ∑ c : LatticeVertex Lx Ly Lz,
          ∫ p in cubeDomain c, H p ![stdBasis3X, stdBasis3Y, stdBasis3Z] =
      ((1 : ℂ) / (2 * Real.pi)) *
        ∑ p : LatticePlaquette Lx Ly Lz,
          plaquetteIntegral p (B (plaquetteNegCube p) - B (plaquettePosCube p)) := by
  congr 1
  have hcube (c : LatticeVertex Lx Ly Lz) :
      (∫ p in cubeDomain c, H p ![stdBasis3X, stdBasis3Y, stdBasis3Z]) =
        (plaquetteIntegral (0, stepPos 0 c) (B c) - plaquetteIntegral (0, c) (B c)) +
        (plaquetteIntegral (1, stepPos 1 c) (B c) - plaquetteIntegral (1, c) (B c)) +
        (plaquetteIntegral (2, stepPos 2 c) (B c) - plaquetteIntegral (2, c) (B c)) := by
    have hmeas : MeasurableSet (cubeDomain c) := by
      rw [cubeDomain_def, boxSet3_def]
      exact measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
    rcases faceIntegral_pos_eq_plaquette (hB_per c) c with ⟨hx, hy, hz⟩
    rw [setIntegral_congr_fun hmeas fun p hp ↦ congrFun (congrArg DFunLike.coe (hH c p hp)) _,
      cubeDomain_def,
      integral_cube_extDeriv (by linarith) (by linarith) (by linarith) (hB_diff c),
      hx, hy, hz]
    rfl
  simp_rw [hcube, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hshift (dir : Fin 3) :
      (∑ c : LatticeVertex Lx Ly Lz, plaquetteIntegral (dir, stepPos dir c) (B c)) =
        ∑ c : LatticeVertex Lx Ly Lz, plaquetteIntegral (dir, c) (B (stepNeg dir c)) :=
    Fintype.sum_equiv (stepPosEquiv dir) _ _ fun c ↦ by simp
  rw [hshift 0, hshift 1, hshift 2]
  conv_rhs => rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  have hdiff (p : LatticePlaquette Lx Ly Lz) :
      plaquetteIntegral p (B (plaquetteNegCube p) - B (plaquettePosCube p)) =
        plaquetteIntegral p (B (plaquetteNegCube p)) -
          plaquetteIntegral p (B (plaquettePosCube p)) :=
    sum_plaquetteIntegral_sub p
      (fun q hq ↦ (continuousAt_plaquette_cubes hB_diff hB_per p hq).1)
      (fun q hq ↦ (continuousAt_plaquette_cubes hB_diff hB_per p hq).2)
  simp_rw [hdiff, Finset.sum_sub_distrib, plaquetteNegCube_apply, plaquettePosCube_apply]

/-- **Continuum plaquette-to-loop reduction (Eq. (14))**: if `H = dB_c` on each cube `c` and
`B_{c⁻(p)} - B_{c⁺(p)} = dα_p` on each plaquette `p`, then
`(2π)⁻¹ ∑_c ∫_c H = (2π)⁻¹ ∑_p ∮_{∂p} α_p`. -/
theorem windingNumber_eq_sum_plaquette_loop_alpha
    {Lx Ly Lz : ℕ} [NeZero Lx] [NeZero Ly] [NeZero Lz]
    {H : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 3]→L[ℝ] ℂ)}
    {B : LatticeVertex Lx Ly Lz → (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ)}
    {α : LatticePlaquette Lx Ly Lz → (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℂ)}
    (hB_diff : ∀ c, ∀ p ∈ cubeDomain c, ContDiffAt ℝ 1 (B c) p)
    (hB_per : ∀ c, IsPeriodicForm3 Lx Ly Lz (B c))
    (hH : ∀ c, ∀ p ∈ cubeDomain c, H p = extDeriv (B c) p)
    (hα_diff : ∀ p, ∀ q ∈ plaquetteDomain p, ContDiffAt ℝ 1 (α p) q)
    (hB_exact : ∀ p, ∀ q ∈ plaquetteDomain p,
      (B (plaquetteNegCube p) - B (plaquettePosCube p)) q = extDeriv (α p) q) :
    ((1 : ℂ) / (2 * Real.pi)) *
        ∑ c : LatticeVertex Lx Ly Lz,
          ∫ p in cubeDomain c, H p ![stdBasis3X, stdBasis3Y, stdBasis3Z] =
      ((1 : ℂ) / (2 * Real.pi)) *
        ∑ p : LatticePlaquette Lx Ly Lz, plaquetteBoundaryIntegral p (α p) := by
  rw [windingNumber_eq_sum_plaquette_diff_B hB_diff hB_per hH]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hcongr : plaquetteIntegral p (B (plaquetteNegCube p) - B (plaquettePosCube p)) =
      plaquetteIntegral p (extDeriv (α p)) := by
    rcases p with ⟨dir, i, j, k⟩
    rw [plaquetteIntegral_def, plaquetteIntegral_def]
    fin_cases dir
    · rw [faceIntegralYZ_def, faceIntegralYZ_def]
      refine setIntegral_congr_fun measurableSet_Icc fun q hq ↦ ?_
      have hmem : ((i.val : ℝ), q.1, q.2) ∈ plaquetteDomain ((0 : Fin 3), i, j, k) :=
        ⟨rfl, ⟨hq.1.1, hq.2.1⟩, ⟨hq.1.2, hq.2.2⟩⟩
      exact congrFun (congrArg DFunLike.coe (hB_exact _ _ hmem)) _
    · rw [faceIntegralZX_def, faceIntegralZX_def]
      refine setIntegral_congr_fun measurableSet_Icc fun q hq ↦ ?_
      have hmem : (q.2, (j.val : ℝ), q.1) ∈ plaquetteDomain ((1 : Fin 3), i, j, k) :=
        ⟨⟨hq.1.2, hq.2.2⟩, rfl, ⟨hq.1.1, hq.2.1⟩⟩
      exact congrFun (congrArg DFunLike.coe (hB_exact _ _ hmem)) _
    · rw [faceIntegralXY_def, faceIntegralXY_def]
      refine setIntegral_congr_fun measurableSet_Icc fun q hq ↦ ?_
      have hmem : (q.1, q.2, (k.val : ℝ)) ∈ plaquetteDomain ((2 : Fin 3), i, j, k) :=
        ⟨⟨hq.1.1, hq.2.1⟩, ⟨hq.1.2, hq.2.2⟩, rfl⟩
      exact congrFun (congrArg DFunLike.coe (hB_exact _ _ hmem)) _
  rw [hcongr, plaquetteIntegral_extDeriv p (hα_diff p)]

private lemma setIntegral_Icc_nat_eq_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) {h : ℝ → E} (hh : IntegrableOn h (Icc (0 : ℝ) (N : ℝ))) :
    (∫ x in Icc (0 : ℝ) (N : ℝ), h x) =
      ∑ i : Fin N, ∫ x in Icc (i.val : ℝ) ((i.val : ℝ) + 1), h x := by
  induction N with
  | zero =>
    rw [integral_Icc_eq_integral_Ioc]
    simp
  | succ N ih =>
    have hunion : Ioc (0 : ℝ) ((N + 1 : ℕ) : ℝ) =
        Ioc (0 : ℝ) (N : ℝ) ∪ Ioc (N : ℝ) ((N : ℝ) + 1) := by
      ext x
      simp only [mem_union, mem_Ioc, Nat.cast_add, Nat.cast_one]
      constructor
      · rintro ⟨hx0, hxN1⟩
        by_cases hxN : x ≤ (N : ℝ)
        · exact Or.inl ⟨hx0, hxN⟩
        · exact Or.inr ⟨not_le.mp hxN, hxN1⟩
      · rintro (⟨hx0, hxN⟩ | ⟨hxN, hxN1⟩)
        · exact ⟨hx0, by linarith⟩
        · exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) N], hxN1⟩
    have hdisj : Disjoint (Ioc (0 : ℝ) (N : ℝ)) (Ioc (N : ℝ) ((N : ℝ) + 1)) := by
      rw [Set.disjoint_left]
      intro x ⟨_, hxN⟩ ⟨hxN', _⟩
      linarith
    have hint_ioc : IntegrableOn h (Ioc (0 : ℝ) (N : ℝ) ∪ Ioc (N : ℝ) ((N : ℝ) + 1)) := by
      rw [← hunion]
      exact hh.mono_set Ioc_subset_Icc_self
    rw [integral_Icc_eq_integral_Ioc, hunion,
      setIntegral_union hdisj measurableSet_Ioc (hint_ioc.mono_set subset_union_left)
        (hint_ioc.mono_set subset_union_right),
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc,
      ih (hh.mono_set (Icc_subset_Icc_right (by simp))), Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]

private lemma setIntegral_boxSet3_eq_iterated {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    {f : (ℝ × ℝ × ℝ) → ℂ} (hf : Continuous f) :
    (∫ p in boxSet3 a₁ b₁ a₂ b₂ a₃ b₃, f p) =
      ∫ x in Icc a₁ b₁, ∫ y in Icc a₂ b₂, ∫ z in Icc a₃ b₃, f (x, y, z) := by
  have hcomp : IsCompact (boxSet3 a₁ b₁ a₂ b₂ a₃ b₃) := by
    rw [boxSet3_def]
    exact isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hint1 : IntegrableOn f (Icc a₁ b₁ ×ˢ (Icc a₂ b₂ ×ˢ Icc a₃ b₃))
      ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) := by
    rw [← Measure.volume_eq_prod, ← boxSet3_def]
    exact hf.continuousOn.integrableOn_compact hcomp
  rw [boxSet3_def, Measure.volume_eq_prod, setIntegral_prod f hint1]
  refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
  have hint2 : IntegrableOn (fun q : ℝ × ℝ ↦ f (x, q)) (Icc a₂ b₂ ×ˢ Icc a₃ b₃)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]
    exact (hf.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  rw [Measure.volume_eq_prod, setIntegral_prod (fun q : ℝ × ℝ ↦ f (x, q)) hint2]

/-- **Global 3-torus box integral decomposition**: for any continuous function
`f : (ℝ × ℝ × ℝ) → ℂ`, the integral over the fundamental box `[0, Lx] × [0, Ly] × [0, Lz]`
equals the sum of integrals over all `Lx × Ly × Lz` unit cubes `cubeDomain c`. -/
theorem integral_boxSet3_eq_sum_cubeDomain
    {Lx Ly Lz : ℕ} {f : (ℝ × ℝ × ℝ) → ℂ} (hf : Continuous f) :
    (∫ p in boxSet3 0 Lx 0 Ly 0 Lz, f p) =
      ∑ c : LatticeVertex Lx Ly Lz, ∫ p in cubeDomain c, f p := by
  have hbox_int : IntegrableOn f (boxSet3 0 Lx 0 Ly 0 Lz) := by
    rw [boxSet3_def]
    exact hf.continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hint_x : IntegrableOn
      (fun x : ℝ ↦ ∫ y in Icc (0 : ℝ) Ly, ∫ z in Icc (0 : ℝ) Lz, f (x, y, z))
      (Icc (0 : ℝ) Lx) := by
    have hprod : Integrable f
        ((volume.restrict (Icc (0 : ℝ) Lx)).prod
          (volume.restrict (Icc (0 : ℝ) Ly ×ˢ Icc (0 : ℝ) Lz))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod, ← boxSet3_def]
      exact hbox_int.integrable
    refine hprod.integral_prod_left.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    have hint_yz : IntegrableOn (fun q : ℝ × ℝ ↦ f (x, q)) (Icc (0 : ℝ) Ly ×ˢ Icc (0 : ℝ) Lz)
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
      rw [← Measure.volume_eq_prod]
      exact (hf.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    dsimp only
    rw [Measure.volume_eq_prod, setIntegral_prod (fun q : ℝ × ℝ ↦ f (x, q)) hint_yz]
  rw [setIntegral_boxSet3_eq_iterated hf, setIntegral_Icc_nat_eq_sum Lx hint_x]
  have hsplit_y (i : Fin Lx) :
      (∫ x in Icc (i.val : ℝ) ((i.val : ℝ) + 1),
        ∫ y in Icc (0 : ℝ) Ly, ∫ z in Icc (0 : ℝ) Lz, f (x, y, z)) =
      ∑ j : Fin Ly, ∫ x in Icc (i.val : ℝ) ((i.val : ℝ) + 1),
        ∫ y in Icc (j.val : ℝ) ((j.val : ℝ) + 1), ∫ z in Icc (0 : ℝ) Lz, f (x, y, z) := by
    have hcongr : (∫ x in Icc (i.val : ℝ) ((i.val : ℝ) + 1),
        ∫ y in Icc (0 : ℝ) Ly, ∫ z in Icc (0 : ℝ) Lz, f (x, y, z)) =
        ∫ x in Icc (i.val : ℝ) ((i.val : ℝ) + 1),
          ∑ j : Fin Ly, ∫ y in Icc (j.val : ℝ) ((j.val : ℝ) + 1),
            ∫ z in Icc (0 : ℝ) Lz, f (x, y, z) := by
      refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
      have hy_int : IntegrableOn (fun y : ℝ ↦ ∫ z in Icc (0 : ℝ) Lz, f (x, y, z))
          (Icc (0 : ℝ) Ly) := by
        have hxy : Integrable (fun q : ℝ × ℝ ↦ f (x, q))
            ((volume.restrict (Icc (0 : ℝ) Ly)).prod (volume.restrict (Icc (0 : ℝ) Lz))) := by
          rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
          exact (hf.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
            (isCompact_Icc.prod isCompact_Icc)
        exact hxy.integral_prod_left
      exact setIntegral_Icc_nat_eq_sum Ly hy_int
    rw [hcongr]
    refine integral_finsetSum Finset.univ fun j _ ↦ ?_
    have hsub_int : IntegrableOn f
        (Icc (i.val : ℝ) ((i.val : ℝ) + 1) ×ˢ
          (Icc (j.val : ℝ) ((j.val : ℝ) + 1) ×ˢ Icc (0 : ℝ) Lz))
        ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) := by
      rw [← Measure.volume_eq_prod]
      exact hf.continuousOn.integrableOn_compact
        (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
    have hprod_ij : Integrable f
        ((volume.restrict (Icc (i.val : ℝ) ((i.val : ℝ) + 1))).prod
          (volume.restrict (Icc (j.val : ℝ) ((j.val : ℝ) + 1) ×ˢ Icc (0 : ℝ) Lz))) := by
      rw [Measure.prod_restrict]
      exact hsub_int.integrable
    refine hprod_ij.integral_prod_left.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    have hyz : IntegrableOn (fun q : ℝ × ℝ ↦ f (x, q))
        (Icc (j.val : ℝ) ((j.val : ℝ) + 1) ×ˢ Icc (0 : ℝ) Lz)
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
      rw [← Measure.volume_eq_prod]
      exact (hf.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    dsimp only
    rw [Measure.volume_eq_prod, setIntegral_prod (fun q : ℝ × ℝ ↦ f (x, q)) hyz]
  have hsplit_z (i : Fin Lx) (j : Fin Ly) :
      (∫ x in Icc (i.val : ℝ) ((i.val : ℝ) + 1),
        ∫ y in Icc (j.val : ℝ) ((j.val : ℝ) + 1), ∫ z in Icc (0 : ℝ) Lz, f (x, y, z)) =
      ∑ k : Fin Lz, ∫ x in Icc (i.val : ℝ) ((i.val : ℝ) + 1),
        ∫ y in Icc (j.val : ℝ) ((j.val : ℝ) + 1),
          ∫ z in Icc (k.val : ℝ) ((k.val : ℝ) + 1), f (x, y, z) := by
    have hinner (x : ℝ) :
        (∫ y in Icc (j.val : ℝ) ((j.val : ℝ) + 1), ∫ z in Icc (0 : ℝ) Lz, f (x, y, z)) =
        ∑ k : Fin Lz, ∫ y in Icc (j.val : ℝ) ((j.val : ℝ) + 1),
          ∫ z in Icc (k.val : ℝ) ((k.val : ℝ) + 1), f (x, y, z) := by
      have hcongr : (∫ y in Icc (j.val : ℝ) ((j.val : ℝ) + 1),
          ∫ z in Icc (0 : ℝ) Lz, f (x, y, z)) =
          ∫ y in Icc (j.val : ℝ) ((j.val : ℝ) + 1),
            ∑ k : Fin Lz, ∫ z in Icc (k.val : ℝ) ((k.val : ℝ) + 1), f (x, y, z) := by
        refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
        have hz_int : IntegrableOn (fun z : ℝ ↦ f (x, y, z)) (Icc (0 : ℝ) Lz) :=
          (hf.comp (continuous_const.prodMk
            (continuous_const.prodMk continuous_id))).continuousOn.integrableOn_compact
            isCompact_Icc
        exact setIntegral_Icc_nat_eq_sum Lz hz_int
      rw [hcongr]
      refine integral_finsetSum Finset.univ fun k _ ↦ ?_
      have hjk : Integrable (fun q : ℝ × ℝ ↦ f (x, q))
          ((volume.restrict (Icc (j.val : ℝ) ((j.val : ℝ) + 1))).prod
            (volume.restrict (Icc (k.val : ℝ) ((k.val : ℝ) + 1)))) := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        exact (hf.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)
      exact hjk.integral_prod_left
    simp_rw [hinner]
    refine integral_finsetSum Finset.univ fun k _ ↦ ?_
    have hijk : Integrable f
        ((volume.restrict (Icc (i.val : ℝ) ((i.val : ℝ) + 1))).prod
          (volume.restrict
            (Icc (j.val : ℝ) ((j.val : ℝ) + 1) ×ˢ Icc (k.val : ℝ) ((k.val : ℝ) + 1)))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hf.continuousOn.integrableOn_compact
        (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
    refine hijk.integral_prod_left.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    have hyz : IntegrableOn (fun q : ℝ × ℝ ↦ f (x, q))
        (Icc (j.val : ℝ) ((j.val : ℝ) + 1) ×ˢ Icc (k.val : ℝ) ((k.val : ℝ) + 1))
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
      rw [← Measure.volume_eq_prod]
      exact (hf.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    dsimp only
    rw [Measure.volume_eq_prod, setIntegral_prod (fun q : ℝ × ℝ ↦ f (x, q)) hyz]
  simp_rw [hsplit_y, hsplit_z]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [cubeDomain_def, setIntegral_boxSet3_eq_iterated hf]

/-- **Global 3-torus box Stokes reduction**: under the hypotheses of
`windingNumber_eq_sum_plaquette_loop_alpha` together with continuity of `H`, the winding integral
over the full 3-torus box `[0, Lx] × [0, Ly] × [0, Lz]` equals `(2π)⁻¹ ∑_p ∮_{∂p} α_p`. -/
theorem windingNumber_torusBox_eq_sum_plaquette_loop_alpha
    {Lx Ly Lz : ℕ} [NeZero Lx] [NeZero Ly] [NeZero Lz]
    {H : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 3]→L[ℝ] ℂ)}
    {B : LatticeVertex Lx Ly Lz → (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ)}
    {α : LatticePlaquette Lx Ly Lz → (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℂ)}
    (hB_diff : ∀ c, ∀ p ∈ cubeDomain c, ContDiffAt ℝ 1 (B c) p)
    (hB_per : ∀ c, IsPeriodicForm3 Lx Ly Lz (B c))
    (hH : ∀ c, ∀ p ∈ cubeDomain c, H p = extDeriv (B c) p)
    (hα_diff : ∀ p, ∀ q ∈ plaquetteDomain p, ContDiffAt ℝ 1 (α p) q)
    (hB_exact : ∀ p, ∀ q ∈ plaquetteDomain p,
      (B (plaquetteNegCube p) - B (plaquettePosCube p)) q = extDeriv (α p) q)
    (hH_cont : Continuous H) :
    ((1 : ℂ) / (2 * Real.pi)) *
        (∫ p in boxSet3 0 Lx 0 Ly 0 Lz, H p ![stdBasis3X, stdBasis3Y, stdBasis3Z]) =
      ((1 : ℂ) / (2 * Real.pi)) *
        ∑ p : LatticePlaquette Lx Ly Lz, plaquetteBoundaryIntegral p (α p) := by
  have hcont : Continuous (fun p ↦ H p ![stdBasis3X, stdBasis3Y, stdBasis3Z]) :=
    (ContinuousAlternatingMap.apply ℝ (ℝ × ℝ × ℝ) ℂ
      ![stdBasis3X, stdBasis3Y, stdBasis3Z]).continuous.comp hH_cont
  rw [integral_boxSet3_eq_sum_cubeDomain hcont]
  exact windingNumber_eq_sum_plaquette_loop_alpha hB_diff hB_per hH hα_diff hB_exact

private noncomputable def coordXCLM : (ℝ × ℝ × ℝ) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))

private noncomputable def coordYCLM : (ℝ × ℝ × ℝ) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))

private noncomputable def coordZCLM : (ℝ × ℝ × ℝ) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))

private noncomputable def dzForm1 : (ℝ × ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ × ℝ) ℂ (0 : Fin 1) coordZCLM

private noncomputable def dyDzForm2 : (ℝ × ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.alternatizeUncurryFin (coordYCLM.smulRight dzForm1)

private noncomputable def dxDyDzForm3 : (ℝ × ℝ × ℝ) [⋀^Fin 3]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.alternatizeUncurryFin (coordXCLM.smulRight dyDzForm2)

private lemma dyDzForm2_basis : dyDzForm2 ![stdBasis3Y, stdBasis3Z] = 1 := by
  rw [dyDzForm2, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
  have hr0 : Fin.removeNth (0 : Fin 2) ![stdBasis3Y, stdBasis3Z] = ![stdBasis3Z] := by
    funext j; fin_cases j; rfl
  have hr1 : Fin.removeNth (1 : Fin 2) ![stdBasis3Y, stdBasis3Z] = ![stdBasis3Y] := by
    funext j; fin_cases j; rfl
  rw [hr0, hr1]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    Matrix.cons_val_zero, Matrix.cons_val_one, ContinuousLinearMap.smulRight_apply]
  have hy : coordYCLM stdBasis3Y = 1 := by simp [coordYCLM, stdBasis3Y_eq]
  have hz : coordYCLM stdBasis3Z = 0 := by simp [coordYCLM, stdBasis3Z_eq]
  rw [hy, hz, one_smul, zero_smul]
  simp [dzForm1, coordZCLM, stdBasis3Z_eq]

private lemma dxDyDzForm3_basis : dxDyDzForm3 ![stdBasis3X, stdBasis3Y, stdBasis3Z] = 1 := by
  rw [dxDyDzForm3, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_three]
  have hr0 : Fin.removeNth (0 : Fin 3) ![stdBasis3X, stdBasis3Y, stdBasis3Z] =
      ![stdBasis3Y, stdBasis3Z] := by funext j; fin_cases j <;> rfl
  have hr1 : Fin.removeNth (1 : Fin 3) ![stdBasis3X, stdBasis3Y, stdBasis3Z] =
      ![stdBasis3X, stdBasis3Z] := by funext j; fin_cases j <;> rfl
  have hr2 : Fin.removeNth (2 : Fin 3) ![stdBasis3X, stdBasis3Y, stdBasis3Z] =
      ![stdBasis3X, stdBasis3Y] := by funext j; fin_cases j <;> rfl
  rw [hr0, hr1, hr2]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, Fin.val_two,
    neg_one_sq, Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    ContinuousLinearMap.smulRight_apply]
  have hx : coordXCLM stdBasis3X = 1 := by simp [coordXCLM, stdBasis3X_eq]
  have hy : coordXCLM stdBasis3Y = 0 := by simp [coordXCLM, stdBasis3Y_eq]
  have hz : coordXCLM stdBasis3Z = 0 := by simp [coordXCLM, stdBasis3Z_eq]
  rw [hx, hy, hz, one_smul, zero_smul]
  simp only [ContinuousAlternatingMap.coe_zero, Pi.zero_apply, neg_zero, add_zero,
    dyDzForm2_basis]

private def witnessGridBool (c : LatticeVertex 2 2 2) : Bool :=
  decide ((c.1.val + c.2.1.val + c.2.2.val) % 2 = 0)

private def witnessGridCoeff (c : LatticeVertex 2 2 2) : ℂ :=
  if witnessGridBool c then 1 else 0

private lemma witnessGridBool_neg_ne_pos (p : LatticePlaquette 2 2 2) :
    witnessGridBool (plaquetteNegCube p) ≠ witnessGridBool (plaquettePosCube p) := by
  rcases p with ⟨dir, i, j, k⟩
  fin_cases dir <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [witnessGridBool, plaquetteNegCube_apply, plaquettePosCube_apply,
      stepNeg_zero, stepNeg_one, stepNeg_two]

/-- Unconditional non-vacuity witness for `windingNumber_eq_sum_plaquette_loop_alpha` and
`windingNumber_torusBox_eq_sum_plaquette_loop_alpha` on `2 × 2 × 2` with `H ≠ 0`, `B c ≠ 0`,
and `α p ≠ 0`. -/
theorem nonvacuity_windingNumber_eq_sum_plaquette_loop_alpha :
    let L : PeriodicCubicLattice3 := ⟨2, 2, 2, le_rfl, le_rfl, le_rfl⟩
    ∃ (H : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 3]→L[ℝ] ℂ))
      (B : LatticeVertex L.Lx L.Ly L.Lz → (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ))
      (α : LatticePlaquette L.Lx L.Ly L.Lz → (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℂ)),
      Continuous H ∧
      (∀ c, ∀ p ∈ cubeDomain c, ContDiffAt ℝ 1 (B c) p) ∧
      (∀ c, IsPeriodicForm3 L.Lx L.Ly L.Lz (B c)) ∧
      (∀ c, ∀ p ∈ cubeDomain c, H p = extDeriv (B c) p) ∧
      (∀ p, ∀ q ∈ plaquetteDomain p, ContDiffAt ℝ 1 (α p) q) ∧
      (∀ p, ∀ q ∈ plaquetteDomain p,
        (B (plaquetteNegCube p) - B (plaquettePosCube p)) q = extDeriv (α p) q) ∧
      H ≠ 0 ∧
      (∀ c, B c ≠ 0) ∧
      (∀ p, α p ≠ 0) ∧
      ((1 : ℂ) / (2 * Real.pi)) *
          (∫ p in boxSet3 0 L.Lx 0 L.Ly 0 L.Lz, H p ![stdBasis3X, stdBasis3Y, stdBasis3Z]) =
        ((1 : ℂ) / (2 * Real.pi)) *
          ∑ p : LatticePlaquette L.Lx L.Ly L.Lz, plaquetteBoundaryIntegral p (α p) := by
  let L : PeriodicCubicLattice3 := ⟨2, 2, 2, le_rfl, le_rfl, le_rfl⟩
  let H : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 3]→L[ℝ] ℂ) :=
    fun q ↦ ((Real.pi * Real.cos (Real.pi * q.1) : ℝ) : ℂ) • dxDyDzForm3
  let B : LatticeVertex L.Lx L.Ly L.Lz → (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ) :=
    fun c q ↦ ((Real.sin (Real.pi * q.1) : ℂ) + witnessGridCoeff c) • dyDzForm2
  let α : LatticePlaquette L.Lx L.Ly L.Lz → (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℂ) :=
    fun p q ↦ (witnessGridCoeff (plaquetteNegCube p) - witnessGridCoeff (plaquettePosCube p)) •
      (coordYCLM.smulRight dzForm1) q
  have hH_cont : Continuous H := by
    have hscalar : Continuous fun q : ℝ × ℝ × ℝ ↦
        ((Real.pi * Real.cos (Real.pi * q.1) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp
        (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_fst)))
    exact hscalar.smul continuous_const
  have hB_diff : ∀ c, ∀ p ∈ cubeDomain c, ContDiffAt ℝ 1 (B c) p := by
    intro c p _
    have hscalar : ContDiff ℝ 1 fun q : ℝ × ℝ × ℝ ↦
        (Real.sin (Real.pi * q.1) : ℂ) + witnessGridCoeff c :=
      (Complex.ofRealCLM.contDiff.comp
        (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst))).add contDiff_const
    exact (hscalar.smul contDiff_const).contDiffAt
  have hB_per : ∀ c, IsPeriodicForm3 L.Lx L.Ly L.Lz (B c) := by
    intro c
    refine ⟨fun x y z ↦ ?_, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
    have hsin : Real.sin (Real.pi * (x + ((2 : ℕ) : ℝ))) = Real.sin (Real.pi * x) := by
      rw [Nat.cast_ofNat, mul_add, mul_comm Real.pi 2, Real.sin_add_two_pi]
    change ((Real.sin (Real.pi * (x + ((2 : ℕ) : ℝ))) : ℂ) + witnessGridCoeff c) • dyDzForm2 =
      ((Real.sin (Real.pi * x) : ℂ) + witnessGridCoeff c) • dyDzForm2
    rw [hsin]
  have hH : ∀ c, ∀ p ∈ cubeDomain c, H p = extDeriv (B c) p := by
    intro c q _
    let φ : (ℝ × ℝ × ℝ) → ℂ := fun r ↦ (Real.sin (Real.pi * r.1) : ℂ) + witnessGridCoeff c
    let s : ℂ := ((Real.pi * Real.cos (Real.pi * q.1) : ℝ) : ℂ)
    let smul2 : ℂ →L[ℝ] ((ℝ × ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ) :=
      (1 : ℂ →L[ℝ] ℂ).smulRight dyDzForm2
    have hsin_deriv : HasDerivAt (fun x : ℝ ↦ Real.sin (Real.pi * x))
        (Real.pi * Real.cos (Real.pi * q.1)) q.1 := by
      simpa [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_sin (Real.pi * q.1)).comp q.1 ((hasDerivAt_id q.1).const_mul Real.pi)
    have hφ_fderiv : HasFDerivAt φ (s • coordXCLM) q := by
      have hc := (Complex.ofRealCLM.hasFDerivAt.comp q
        (hsin_deriv.hasFDerivAt.comp q hasFDerivAt_fst)).add_const (witnessGridCoeff c)
      refine hc.congr_fderiv ?_
      apply ContinuousLinearMap.ext
      intro u
      simp [s, coordXCLM, ContinuousLinearMap.toSpanSingleton_apply]
      ring
    have hB_fderiv : HasFDerivAt (B c) (s • (coordXCLM.smulRight dyDzForm2)) q := by
      have hc := smul2.hasFDerivAt.comp q hφ_fderiv
      refine hc.congr_fderiv ?_
      apply ContinuousLinearMap.ext
      intro u
      apply ContinuousAlternatingMap.ext
      intro v
      simp [smul2, ContinuousLinearMap.smulRight_apply, smul_smul]
    have hfd : fderiv ℝ (B c) q = s • (coordXCLM.smulRight dyDzForm2) :=
      hB_fderiv.fderiv
    rw [extDeriv, hfd, ContinuousAlternatingMap.alternatizeUncurryFin_smul]
    rfl
  have hα_diff : ∀ p, ∀ q ∈ plaquetteDomain p, ContDiffAt ℝ 1 (α p) q := by
    intro p q _
    exact ((coordYCLM.smulRight dzForm1).contDiff.const_smul _).contDiffAt
  have hB_exact : ∀ p, ∀ q ∈ plaquetteDomain p,
      (B (plaquetteNegCube p) - B (plaquettePosCube p)) q = extDeriv (α p) q := by
    intro p q _
    rw [Pi.sub_apply]
    dsimp only [B, α]
    let T : (ℝ × ℝ × ℝ) →L[ℝ] ((ℝ × ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℂ) :=
      (witnessGridCoeff (plaquetteNegCube p) - witnessGridCoeff (plaquettePosCube p)) •
        (coordYCLM.smulRight dzForm1)
    have hfd : fderiv ℝ (fun r ↦ T r) q = T := T.fderiv
    change ((Real.sin (Real.pi * q.1) : ℂ) + witnessGridCoeff (plaquetteNegCube p)) • dyDzForm2 -
        ((Real.sin (Real.pi * q.1) : ℂ) + witnessGridCoeff (plaquettePosCube p)) • dyDzForm2 =
      extDeriv T q
    rw [extDeriv, hfd]
    simp only [T, ContinuousAlternatingMap.alternatizeUncurryFin_smul]
    change ((Real.sin (Real.pi * q.1) : ℂ) + witnessGridCoeff (plaquetteNegCube p)) • dyDzForm2 -
        ((Real.sin (Real.pi * q.1) : ℂ) + witnessGridCoeff (plaquettePosCube p)) • dyDzForm2 =
      (witnessGridCoeff (plaquetteNegCube p) - witnessGridCoeff (plaquettePosCube p)) • dyDzForm2
    apply ContinuousAlternatingMap.ext
    intro v
    simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul]
    ring
  have hH_ne : H ≠ 0 := by
    intro h0
    have hev := DFunLike.congr_fun (congrFun h0 (0, 0, 0))
      ![stdBasis3X, stdBasis3Y, stdBasis3Z]
    have h0' : ((0 : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 3]→L[ℝ] ℂ)) (0, 0, 0))
        ![stdBasis3X, stdBasis3Y, stdBasis3Z] = 0 := rfl
    rw [h0'] at hev
    simp only [H, mul_zero, Real.cos_zero, mul_one, ContinuousAlternatingMap.smul_apply,
      dxDyDzForm3_basis, smul_eq_mul, mul_one, Complex.ofReal_eq_zero] at hev
    exact Real.pi_ne_zero hev
  have hB_ne : ∀ c, B c ≠ 0 := by
    intro c h0
    have hev := DFunLike.congr_fun (congrFun h0 (1 / 2, 0, 0)) ![stdBasis3Y, stdBasis3Z]
    have h0' : ((0 : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ)) (1 / 2, 0, 0))
        ![stdBasis3Y, stdBasis3Z] = 0 := rfl
    rw [h0'] at hev
    have hsin : Real.sin (Real.pi * (1 / 2 : ℝ)) = 1 := by
      rw [← mul_div_assoc, mul_one, Real.sin_pi_div_two]
    simp only [B, hsin, Complex.ofReal_one, ContinuousAlternatingMap.smul_apply,
      dyDzForm2_basis, smul_eq_mul, mul_one] at hev
    cases hb : witnessGridBool c <;> simp [witnessGridCoeff, hb] at hev
  have hα_ne : ∀ p, α p ≠ 0 := by
    intro p h0
    have hev := DFunLike.congr_fun (congrFun h0 (0, 1, 0)) ![stdBasis3Z]
    have h0' : ((0 : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℂ)) (0, 1, 0))
        ![stdBasis3Z] = 0 := rfl
    rw [h0'] at hev
    have hval : (coordYCLM.smulRight dzForm1) (0, 1, 0) ![stdBasis3Z] = 1 := by
      simp [coordYCLM, dzForm1, coordZCLM, stdBasis3Z_eq]
    simp only [α, ContinuousAlternatingMap.smul_apply, hval, smul_eq_mul, mul_one] at hev
    dsimp only [witnessGridCoeff] at hev
    have hne := witnessGridBool_neg_ne_pos p
    cases h1 : witnessGridBool (plaquetteNegCube p) <;>
      cases h2 : witnessGridBool (plaquettePosCube p) <;>
      rw [h1, h2] at hev hne
    · exact absurd rfl hne
    · norm_num at hev
    · norm_num at hev
    · exact absurd rfl hne
  exact ⟨H, B, α, hH_cont, hB_diff, hB_per, hH, hα_diff, hB_exact, hH_ne, hB_ne, hα_ne,
    windingNumber_torusBox_eq_sum_plaquette_loop_alpha hB_diff hB_per hH hα_diff hB_exact hH_cont⟩

end Papers.arxiv_2403_05291
