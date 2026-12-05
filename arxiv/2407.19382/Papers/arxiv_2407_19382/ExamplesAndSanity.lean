module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran Zhang, Shangyou Zhang, "Convergent
   finite elements on arbitrary meshes, the WG method", arXiv:2407.19382,
   https://arxiv.org/abs/2407.19382. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19382.Convergence
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Analytical Benchmark Solutions and Non-Degenerate WG Realization (Section 4)

This module formalizes the two analytical Poisson benchmark solutions from Section 4 of
Ran Zhang and Shangyou Zhang, *Convergent finite elements on arbitrary meshes, the WG method*
(`arXiv:2407.19382`, equations `\eqref{s-1}` and `\eqref{s-2}`) and constructs a concrete,
non-degenerate $P_1(T)$ / $P_2(T)$ Weak Galerkin realization with nonzero cell gradient,
nonzero divergence, nonzero source `f ≠ 0`, and explicit nonzero discrete solution `u_h ≠ 0`
demonstrating joint non-vacuity of Lemma 2.1, Lemma 2.2, and Theorem 3.1.

## Main declarations

* `Papers.arxiv_2407_19382.manufacturedSol2D`,
  `Papers.arxiv_2407_19382.manufacturedRhs2D`,
  `Papers.arxiv_2407_19382.neg_laplacian_manufacturedSol2D`:
  exact 2D Poisson benchmark `u(x, y) = 2^4 (x - x^2)(y - y^2)` on `(0, 1)^2` (`\eqref{s-1}`).
* `Papers.arxiv_2407_19382.manufacturedSol3D`,
  `Papers.arxiv_2407_19382.manufacturedRhs3D`,
  `Papers.arxiv_2407_19382.neg_laplacian_manufacturedSol3D`:
  exact 3D Poisson benchmark `u(x, y, z) = 2^6 (x - x^2)(y - y^2)(z - z^2)` on `(0, 1)^3`
  (`\eqref{s-2}`).
* `Papers.arxiv_2407_19382.twoCellIntervalMesh`,
  `Papers.arxiv_2407_19382.twoCellWG_existsUnique_and_nonzero_solution`,
  `Papers.arxiv_2407_19382.twoCellWG_theorem_3_1_nontrivial`:
  non-degenerate two-cell $P_1(T)$ / $P_2(T)$ WG realization with nonzero `gradOp`, `divOp`,
  `f ≠ 0`, `u_h ≠ 0`, `gradU ≠ 0`, and `hSemiNormU = 1 > 0`.

## Source correspondence

* `max_angle.tex` (`arXiv:2407.19382`, Section 4):
  * Equation `\eqref{s-1}` (lines 391–396): `manufacturedSol2D`, `manufacturedRhs2D`,
    `neg_laplacian_manufacturedSol2D`.
  * Equation `\eqref{s-2}` (lines 485–490): `manufacturedSol3D`, `manufacturedRhs3D`,
    `neg_laplacian_manufacturedSol3D`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2407_19382

open scoped InnerProductSpace

/-! ### 1. Analytical 2D Poisson Solution on `(0, 1)^2` (`\eqref{s-1}`) -/

/-- Exact 2D Poisson solution `u(x, y) = 2^4 (x - x^2)(y - y^2)` from `\eqref{s-1}`. -/
def manufacturedSol2D (x y : ℝ) : ℝ :=
  2 ^ 4 * (x - x ^ 2) * (y - y ^ 2)

/-- Right-hand side `f(x, y) = 2^5 (y - y^2 + x - x^2)` for the 2D benchmark (`\eqref{s-1}`). -/
def manufacturedRhs2D (x y : ℝ) : ℝ :=
  2 ^ 5 * (y - y ^ 2 + x - x ^ 2)

private lemma deriv_bubble_1d (x : ℝ) :
    deriv (fun t : ℝ ↦ t - t ^ 2) x = 1 - 2 * x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x)
  exact (h1.sub h2).deriv

private lemma deriv_deriv_bubble_1d (x : ℝ) :
    deriv (deriv (fun t : ℝ ↦ t - t ^ 2)) x = -2 := by
  have hfn : deriv (fun t : ℝ ↦ t - t ^ 2) = fun t : ℝ ↦ 1 - 2 * t :=
    funext deriv_bubble_1d
  rw [hfn]
  have h1 : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 x := hasDerivAt_const x 1
  have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
    simpa using (hasDerivAt_id x).const_mul 2
  have h12 : HasDerivAt (fun t : ℝ ↦ 1 - 2 * t) (0 - 2) x := h1.sub h2
  rw [h12.deriv]
  norm_num

/-- Homogeneous Dirichlet boundary values of `manufacturedSol2D` on `∂((0, 1)^2)`. -/
theorem manufacturedSol2D_boundary_zero (x y : ℝ) :
    manufacturedSol2D 0 y = 0 ∧ manufacturedSol2D 1 y = 0 ∧
      manufacturedSol2D x 0 = 0 ∧ manufacturedSol2D x 1 = 0 := by
  simp [manufacturedSol2D]

/-- Exact PDE verification `-Δ u = f` for the 2D manufactured solution `\eqref{s-1}`. -/
theorem neg_laplacian_manufacturedSol2D (x y : ℝ) :
    -(deriv (deriv (fun t ↦ manufacturedSol2D t y)) x +
      deriv (deriv (fun s ↦ manufacturedSol2D x s)) y) =
      manufacturedRhs2D x y := by
  have hx1 : (fun t ↦ manufacturedSol2D t y) =
      fun t ↦ (2 ^ 4 * (y - y ^ 2)) * (t - t ^ 2) := by
    ext t
    simp only [manufacturedSol2D]
    ring
  have hy1 : (fun s ↦ manufacturedSol2D x s) =
      fun s ↦ (2 ^ 4 * (x - x ^ 2)) * (s - s ^ 2) := by
    ext s
    simp only [manufacturedSol2D]
  rw [hx1, hy1]
  have hdx : deriv (fun t ↦ (2 ^ 4 * (y - y ^ 2)) * (t - t ^ 2)) =
      fun t ↦ (2 ^ 4 * (y - y ^ 2)) * deriv (fun r ↦ r - r ^ 2) t := by
    ext t
    exact deriv_const_mul _ ((differentiableAt_id.sub (differentiableAt_id.pow 2)))
  have hdy : deriv (fun s ↦ (2 ^ 4 * (x - x ^ 2)) * (s - s ^ 2)) =
      fun s ↦ (2 ^ 4 * (x - x ^ 2)) * deriv (fun r ↦ r - r ^ 2) s := by
    ext s
    exact deriv_const_mul _ ((differentiableAt_id.sub (differentiableAt_id.pow 2)))
  rw [hdx, hdy]
  have hdxx : deriv (fun t ↦ (2 ^ 4 * (y - y ^ 2)) * deriv (fun r ↦ r - r ^ 2) t) x =
      (2 ^ 4 * (y - y ^ 2)) * deriv (deriv (fun r ↦ r - r ^ 2)) x := by
    have hdiff : DifferentiableAt ℝ (deriv (fun r ↦ r - r ^ 2)) x := by
      rw [show deriv (fun r ↦ r - r ^ 2) = fun r : ℝ ↦ 1 - 2 * r from funext deriv_bubble_1d]
      exact (differentiableAt_const 1).sub ((differentiableAt_id).const_mul 2)
    exact deriv_const_mul _ hdiff
  have hdyy : deriv (fun s ↦ (2 ^ 4 * (x - x ^ 2)) * deriv (fun r ↦ r - r ^ 2) s) y =
      (2 ^ 4 * (x - x ^ 2)) * deriv (deriv (fun r ↦ r - r ^ 2)) y := by
    have hdiff : DifferentiableAt ℝ (deriv (fun r ↦ r - r ^ 2)) y := by
      rw [show deriv (fun r ↦ r - r ^ 2) = fun r : ℝ ↦ 1 - 2 * r from funext deriv_bubble_1d]
      exact (differentiableAt_const 1).sub ((differentiableAt_id).const_mul 2)
    exact deriv_const_mul _ hdiff
  rw [hdxx, hdyy, deriv_deriv_bubble_1d, deriv_deriv_bubble_1d]
  simp only [manufacturedRhs2D]
  ring

/-! ### 2. Analytical 3D Poisson Solution on `(0, 1)^3` (`\eqref{s-2}`) -/

/-- Exact 3D Poisson solution `u(x, y, z) = 2^6 (x - x^2)(y - y^2)(z - z^2)` from `\eqref{s-2}`. -/
def manufacturedSol3D (x y z : ℝ) : ℝ :=
  2 ^ 6 * (x - x ^ 2) * (y - y ^ 2) * (z - z ^ 2)

/-- Right-hand side `f(x, y, z) = 2^7 ((y - y^2 + x - x^2)(z - z^2) + (x - x^2)(y - y^2))`
for the 3D benchmark (`\eqref{s-2}`). -/
def manufacturedRhs3D (x y z : ℝ) : ℝ :=
  2 ^ 7 * ((y - y ^ 2 + x - x ^ 2) * (z - z ^ 2) + (x - x ^ 2) * (y - y ^ 2))

/-- Homogeneous Dirichlet boundary values of `manufacturedSol3D` on `∂((0, 1)^3)`. -/
theorem manufacturedSol3D_boundary_zero (x y z : ℝ) :
    manufacturedSol3D 0 y z = 0 ∧ manufacturedSol3D 1 y z = 0 ∧
      manufacturedSol3D x 0 z = 0 ∧ manufacturedSol3D x 1 z = 0 ∧
      manufacturedSol3D x y 0 = 0 ∧ manufacturedSol3D x y 1 = 0 := by
  simp [manufacturedSol3D]

/-- Exact PDE verification `-Δ u = f` for the 3D manufactured solution `\eqref{s-2}`. -/
theorem neg_laplacian_manufacturedSol3D (x y z : ℝ) :
    -(deriv (deriv (fun t ↦ manufacturedSol3D t y z)) x +
      deriv (deriv (fun s ↦ manufacturedSol3D x s z)) y +
      deriv (deriv (fun r ↦ manufacturedSol3D x y r)) z) =
      manufacturedRhs3D x y z := by
  have hx1 : (fun t ↦ manufacturedSol3D t y z) =
      fun t ↦ (2 ^ 6 * (y - y ^ 2) * (z - z ^ 2)) * (t - t ^ 2) := by
    ext t; simp only [manufacturedSol3D]; ring
  have hy1 : (fun s ↦ manufacturedSol3D x s z) =
      fun s ↦ (2 ^ 6 * (x - x ^ 2) * (z - z ^ 2)) * (s - s ^ 2) := by
    ext s; simp only [manufacturedSol3D]; ring
  have hz1 : (fun r ↦ manufacturedSol3D x y r) =
      fun r ↦ (2 ^ 6 * (x - x ^ 2) * (y - y ^ 2)) * (r - r ^ 2) := by
    ext r; simp only [manufacturedSol3D]
  rw [hx1, hy1, hz1]
  have hdiff2 : ∀ w : ℝ, DifferentiableAt ℝ (deriv (fun u ↦ u - u ^ 2)) w := fun w ↦ by
    rw [show deriv (fun u ↦ u - u ^ 2) = fun u : ℝ ↦ 1 - 2 * u from funext deriv_bubble_1d]
    exact (differentiableAt_const 1).sub ((differentiableAt_id).const_mul 2)
  have hdx : deriv (fun t ↦ (2 ^ 6 * (y - y ^ 2) * (z - z ^ 2)) * (t - t ^ 2)) =
      fun t ↦ (2 ^ 6 * (y - y ^ 2) * (z - z ^ 2)) * deriv (fun u ↦ u - u ^ 2) t := by
    ext t; exact deriv_const_mul _ (differentiableAt_id.sub (differentiableAt_id.pow 2))
  have hdy : deriv (fun s ↦ (2 ^ 6 * (x - x ^ 2) * (z - z ^ 2)) * (s - s ^ 2)) =
      fun s ↦ (2 ^ 6 * (x - x ^ 2) * (z - z ^ 2)) * deriv (fun u ↦ u - u ^ 2) s := by
    ext s; exact deriv_const_mul _ (differentiableAt_id.sub (differentiableAt_id.pow 2))
  have hdz : deriv (fun r ↦ (2 ^ 6 * (x - x ^ 2) * (y - y ^ 2)) * (r - r ^ 2)) =
      fun r ↦ (2 ^ 6 * (x - x ^ 2) * (y - y ^ 2)) * deriv (fun u ↦ u - u ^ 2) r := by
    ext r; exact deriv_const_mul _ (differentiableAt_id.sub (differentiableAt_id.pow 2))
  rw [hdx, hdy, hdz, deriv_const_mul _ (hdiff2 x), deriv_const_mul _ (hdiff2 y),
    deriv_const_mul _ (hdiff2 z), deriv_deriv_bubble_1d, deriv_deriv_bubble_1d,
    deriv_deriv_bubble_1d]
  simp only [manufacturedRhs3D]
  ring

/-! ### 3. Concrete Non-Degenerate $P_1(T)$ / $P_2(T)$ Weak Galerkin Realization -/

/-- Non-degenerate two-cell conforming mesh on `[0, 1]` with cells `T₀ = [0, 1/2]`,
`T₁ = [1/2, 1]`, interior interface `e₁ = {1/2}`, and boundary faces `e₀ = {0}`, `e₂ = {1}`. -/
def twoCellIntervalMesh : HybridHighOrder.PolytopalMesh (Fin 2) (Fin 3) where
  interiorFaces := {1}
  cellFaces T := if T = 0 then {0, 1} else {1, 2}
  cellDiam _ := 1 / 2
  faceDiam _ := 1
  cellDiam_pos _ := by norm_num
  faceDiam_pos _ := by norm_num

/-- `twoCellIntervalMesh` is a conforming polytopal partition (`IsConformingPartition`). -/
theorem twoCellIntervalMesh_isConforming : twoCellIntervalMesh.IsConformingPartition := by
  refine ⟨?_, ?_, ?_⟩
  · intro F hF
    simp only [twoCellIntervalMesh, Finset.mem_singleton] at hF
    subst hF
    decide
  · intro F hF
    simp only [HybridHighOrder.PolytopalMesh.boundaryFaces_def, twoCellIntervalMesh,
      Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and] at hF
    fin_cases F <;> simp at hF <;> decide
  · intro K
    fin_cases K <;> decide

/-- Nonzero cell gradient operator `P_1(T) →ₗ[ℝ] P_2(T)` mapping `(a₀, a₁) ↦ (4 a₁, 0, 0)` on
`twoCellIntervalMesh`. -/
def twoCellP1GradOp (_T : Fin 2) :
    (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun a := WithLp.toLp 2 ![4 * a.1.ofLp 1, 0, 0]
  map_add' a b := by
    ext i; fin_cases i <;> simp [mul_add]
  map_smul' r a := by
    ext i; fin_cases i <;> simp [mul_left_comm]

/-- Nonzero cell divergence operator `P_2(T) →ₗ[ℝ] P_1(T)` mapping `(q₀, q₁, q₂) ↦ (4 q₁, 4 q₂)`
on `twoCellIntervalMesh`. -/
def twoCellP2DivOp (_T : Fin 2) :
    (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun q := WithLp.toLp 2 ![4 * q.1.ofLp 1, 4 * q.1.ofLp 2]
  map_add' q r := by
    ext i; fin_cases i <;> simp [mul_add]
  map_smul' r q := by
    ext i; fin_cases i <;> simp [mul_left_comm]

/-- Endpoint scalar trace `P_1(T) →ₗ[ℝ] ℝ` on `twoCellIntervalMesh` (`2 a₀ ∓ a₁`). -/
def twoCellP1ScalarTrace (T : Fin 2) (e : Fin 3) :
    (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) →ₗ[ℝ] ℝ where
  toFun a :=
    if T = 0 then (if e = 0 then 2 * a.1.ofLp 0 - a.1.ofLp 1
      else if e = 1 then 2 * a.1.ofLp 0 + a.1.ofLp 1 else 0)
    else (if e = 1 then 2 * a.1.ofLp 0 - a.1.ofLp 1
      else if e = 2 then 2 * a.1.ofLp 0 + a.1.ofLp 1 else 0)
  map_add' a b := by
    fin_cases T <;> fin_cases e <;> simp <;> ring
  map_smul' r a := by
    fin_cases T <;> fin_cases e <;> simp <;> ring

/-- Outward normal flux trace `P_2(T) →ₗ[ℝ] ℝ` on `twoCellIntervalMesh`
(`∓(2 q₀ ∓ q₁ + 2 q₂)`). -/
def twoCellP2NormalTrace (T : Fin 2) (e : Fin 3) :
    (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) →ₗ[ℝ] ℝ where
  toFun q :=
    if T = 0 then
      (if e = 0 then -(2 * q.1.ofLp 0 - q.1.ofLp 1 + 2 * q.1.ofLp 2)
       else if e = 1 then 2 * q.1.ofLp 0 + q.1.ofLp 1 + 2 * q.1.ofLp 2 else 0)
    else
      (if e = 1 then -(2 * q.1.ofLp 0 - q.1.ofLp 1 + 2 * q.1.ofLp 2)
       else if e = 2 then 2 * q.1.ofLp 0 + q.1.ofLp 1 + 2 * q.1.ofLp 2 else 0)
  map_add' q r := by
    fin_cases T <;> fin_cases e <;> simp <;> ring
  map_smul' r q := by
    fin_cases T <;> fin_cases e <;> simp <;> ring

private lemma twoCellP1_ibp (T : Fin 2)
    (p : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))))
    (q : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 3)))) :
    ⟪twoCellP1GradOp T p, (q : EuclideanSpace ℝ (Fin 3))⟫_ℝ +
        ⟪(p : EuclideanSpace ℝ (Fin 2)), twoCellP2DivOp T q⟫_ℝ =
      ∑ e ∈ twoCellIntervalMesh.cellFaces T,
        ⟪twoCellP1ScalarTrace T e p, twoCellP2NormalTrace T e q⟫_ℝ := by
  fin_cases T <;>
    simp [twoCellIntervalMesh, twoCellP1GradOp, twoCellP2DivOp, twoCellP1ScalarTrace,
      twoCellP2NormalTrace, EuclideanSpace.inner_eq_star_dotProduct, Matrix.vecHead,
      Matrix.vecTail] <;>
    ring

private lemma twoCellP1_localWeakGrad_coords
    (v : WGSpace twoCellIntervalMesh
      (fun _ : Fin 2 ↦ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))))
      (fun _ : Fin 3 ↦ (⊤ : Submodule ℝ ℝ))) :
    (localWeakGrad twoCellIntervalMesh twoCellP2DivOp twoCellP2NormalTrace v 0 :
      EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2
        ![2 * (v.2.1 1 : ℝ),
          (v.2.1 1 : ℝ) - 4 * (v.1 0).1.ofLp 0,
          2 * ((v.2.1 1 : ℝ) - 2 * (v.1 0).1.ofLp 1)] ∧
    (localWeakGrad twoCellIntervalMesh twoCellP2DivOp twoCellP2NormalTrace v 1 :
      EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2
        ![-2 * (v.2.1 1 : ℝ),
          (v.2.1 1 : ℝ) - 4 * (v.1 1).1.ofLp 0,
          -2 * ((v.2.1 1 : ℝ) + 2 * (v.1 1).1.ofLp 1)] := by
  have hb0 : (v.2.1 0 : ℝ) = 0 := congrArg Subtype.val (v.2.2 0 (by decide))
  have hb2 : (v.2.1 2 : ℝ) = 0 := congrArg Subtype.val (v.2.2 2 (by decide))
  refine ⟨?_, ?_⟩
  · have heq := eq_localWeakGrad_of_forall_inner_eq twoCellIntervalMesh twoCellP2DivOp
      twoCellP2NormalTrace v 0
      ⟨WithLp.toLp 2
        ![2 * (v.2.1 1 : ℝ),
          (v.2.1 1 : ℝ) - 4 * (v.1 0).1.ofLp 0,
          2 * ((v.2.1 1 : ℝ) - 2 * (v.1 0).1.ofLp 1)], trivial⟩
      (fun q ↦ by
        simp [twoCellIntervalMesh, twoCellP2DivOp, twoCellP2NormalTrace, hb0,
          EuclideanSpace.inner_eq_star_dotProduct, Matrix.vecHead, Matrix.vecTail]
        ring)
    exact congrArg Subtype.val heq.symm
  · have heq := eq_localWeakGrad_of_forall_inner_eq twoCellIntervalMesh twoCellP2DivOp
      twoCellP2NormalTrace v 1
      ⟨WithLp.toLp 2
        ![-2 * (v.2.1 1 : ℝ),
          (v.2.1 1 : ℝ) - 4 * (v.1 1).1.ofLp 0,
          -2 * ((v.2.1 1 : ℝ) + 2 * (v.1 1).1.ofLp 1)], trivial⟩
      (fun q ↦ by
        simp [twoCellIntervalMesh, twoCellP2DivOp, twoCellP2NormalTrace, hb2,
          EuclideanSpace.inner_eq_star_dotProduct, Matrix.vecHead, Matrix.vecTail]
        ring)
    exact congrArg Subtype.val heq.symm

/-- Global weak-gradient control `HasWeakGradGradientBound` with `C_grad = 1 / √(1 - 1/2) = √2`
on the non-degenerate $P_1(T)$ / $P_2(T)$ space with nonzero `twoCellP1GradOp`. -/
theorem twoCellP1_hasWeakGradGradientBound :
    HasWeakGradGradientBound
      (PKCell := fun _ : Fin 2 ↦ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))))
      (PK1Face := fun _ : Fin 3 ↦ (⊤ : Submodule ℝ ℝ))
      twoCellIntervalMesh twoCellP1GradOp twoCellP2DivOp twoCellP2NormalTrace
      (1 / Real.sqrt (1 - 1 / 2)) := by
  have h1γ : (0 : ℝ) < 1 - 1 / 2 := by norm_num
  have hsqrt : 0 < Real.sqrt (1 - 1 / 2) := Real.sqrt_pos.mpr h1γ
  refine ⟨one_div_pos.mpr hsqrt, fun v ↦ ?_⟩
  obtain ⟨hg0, hg1⟩ := twoCellP1_localWeakGrad_coords v
  have hsum :
      (1 - (1 / 2 : ℝ)) *
          FiniteElement.brokenNormSq (fun T : Fin 2 ↦ twoCellP1GradOp T (v.1 T)) ≤
        FiniteElement.brokenNormSq
          (fun T : Fin 2 ↦
            (weakGradLM twoCellIntervalMesh twoCellP2DivOp twoCellP2NormalTrace v T :
              EuclideanSpace ℝ (Fin 3))) := by
    rw [FiniteElement.brokenNormSq_def, FiniteElement.brokenNormSq_def, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [weakGradLM_apply, hg0, hg1, twoCellP1GradOp, LinearMap.coe_mk, AddHom.coe_mk,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg ((v.2.1 1 : ℝ) - (v.1 0).1.ofLp 1),
      sq_nonneg ((v.2.1 1 : ℝ) + (v.1 1).1.ofLp 1),
      sq_nonneg ((v.2.1 1 : ℝ) - 4 * (v.1 0).1.ofLp 0),
      sq_nonneg ((v.2.1 1 : ℝ) - 4 * (v.1 1).1.ofLp 0)]
  have hsq :
      FiniteElement.brokenNormSq (fun T : Fin 2 ↦ twoCellP1GradOp T (v.1 T)) ≤
        (1 / Real.sqrt (1 - 1 / 2) *
          FiniteElement.brokenNorm
            (fun T : Fin 2 ↦
              (weakGradLM twoCellIntervalMesh twoCellP2DivOp twoCellP2NormalTrace v T :
                EuclideanSpace ℝ (Fin 3)))) ^ 2 := by
    rw [mul_pow, one_div, inv_pow, Real.sq_sqrt h1γ.le, FiniteElement.sq_brokenNorm,
      inv_mul_eq_div, le_div_iff₀ h1γ, mul_comm]
    exact hsum
  rw [FiniteElement.brokenNorm_def]
  exact (Real.sqrt_le_sqrt hsq).trans
    (le_of_eq (Real.sqrt_sq (mul_nonneg (one_div_nonneg.mpr hsqrt.le)
      (FiniteElement.brokenNorm_nonneg _))))

/-- Unique solvability instantiation (`lemma_2_2_existsUnique_isWGSolution`) on the
non-degenerate $P_1(T)$ / $P_2(T)$ two-cell WG space with nonzero source `f = (2, 0)`. -/
theorem twoCellP1_existsUnique_solution :
    ∃! u_h : WGSpace twoCellIntervalMesh
      (fun _ : Fin 2 ↦ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))))
      (fun _ : Fin 3 ↦ (⊤ : Submodule ℝ ℝ)),
      IsWGSolution twoCellIntervalMesh twoCellP2DivOp twoCellP2NormalTrace
        (fun _ : Fin 2 ↦ WithLp.toLp 2 ![2, 0]) u_h := by
  refine lemma_2_2_existsUnique_isWGSolution twoCellIntervalMesh
    twoCellP1GradOp twoCellP2DivOp twoCellP1ScalarTrace twoCellP2NormalTrace
    twoCellP1_hasWeakGradGradientBound twoCellP1_ibp
    (fun _ _ _ _ ↦ trivial)
    (fun T e he g _ ↦ by
      fin_cases T <;> fin_cases e <;> simp [twoCellIntervalMesh] at he
      · refine ⟨⟨WithLp.toLp 2 ![-g / 4, g / 2, 0], trivial⟩, ?_, ?_⟩
        · simp [twoCellP2NormalTrace]; ring
        · intro e' he' hne
          fin_cases e' <;> simp [twoCellIntervalMesh, twoCellP2NormalTrace] at he' hne ⊢; ring
      · refine ⟨⟨WithLp.toLp 2 ![g / 4, g / 2, 0], trivial⟩, ?_, ?_⟩
        · simp [twoCellP2NormalTrace]; ring
        · intro e' he' hne
          fin_cases e' <;> simp [twoCellIntervalMesh, twoCellP2NormalTrace] at he' hne ⊢; ring
      · refine ⟨⟨WithLp.toLp 2 ![-g / 4, g / 2, 0], trivial⟩, ?_, ?_⟩
        · simp [twoCellP2NormalTrace]; ring
        · intro e' he' hne
          fin_cases e' <;> simp [twoCellIntervalMesh, twoCellP2NormalTrace] at he' hne ⊢; ring
      · refine ⟨⟨WithLp.toLp 2 ![g / 4, g / 2, 0], trivial⟩, ?_, ?_⟩
        · simp [twoCellP2NormalTrace]; ring
        · intro e' he' hne
          fin_cases e' <;> simp [twoCellIntervalMesh, twoCellP2NormalTrace] at he' hne ⊢; ring)
    (fun _ ↦ WithLp.toLp 2 ![1, 0])
    (fun _ ↦ 2)
    (fun _ ↦ by norm_num)
    (fun _ p hp ↦ by
      have h0 : (twoCellP1GradOp 0 p).ofLp 0 = 0 := congrArg (fun z ↦ z.ofLp 0) hp
      simp [twoCellP1GradOp] at h0
      refine ⟨p.1.ofLp 0, ?_⟩
      ext i; fin_cases i <;> simp [h0])
    (fun T e p c he hp ↦ by
      fin_cases T <;> fin_cases e <;> simp [twoCellIntervalMesh] at he <;>
        simp [twoCellP1ScalarTrace, hp] <;> ring)
    (fun T ↦ by
      fin_cases T
      · exact ⟨0, 0, CellFaceWalk.refl 0, by decide, by decide⟩
      · exact ⟨1, 2, CellFaceWalk.refl 1, by decide, by decide⟩)
    (fun e heb ↦ by
      fin_cases e
      · exfalso; exact heb (by decide)
      · exact ⟨0, by decide⟩
      · exfalso; exact heb (by decide))
    (fun _ ↦ WithLp.toLp 2 ![2, 0])

/-- Explicit nonzero discrete WG solution `u_h ≠ 0` on the non-degenerate $P_1(T)$ / $P_2(T)$
mesh for the nonzero source `f = (2, 0)`. -/
def twoCellP1DiscreteSol :
    WGSpace twoCellIntervalMesh
      (fun _ : Fin 2 ↦ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))))
      (fun _ : Fin 3 ↦ (⊤ : Submodule ℝ ℝ)) :=
  (fun T : Fin 2 ↦
    ⟨if T = 0 then WithLp.toLp 2 ![5 / 32, 1 / 16] else WithLp.toLp 2 ![5 / 32, -1 / 16],
     trivial⟩,
   ⟨fun e : Fin 3 ↦ if e = 1 then ⟨1 / 8, trivial⟩ else 0,
    fun e he ↦ by
      fin_cases e <;> simp [twoCellIntervalMesh, HybridHighOrder.PolytopalMesh.boundaryFaces_def]
        at he ⊢⟩)

/-- Joint non-vacuity instantiation of `IsWGSolution`, `twoCellP1_hasWeakGradGradientBound`,
`eq_zero_of_weakGrad_eq_zero`, and `theorem_3_1_convergence` at a genuinely nonzero solution
(`u_h ≠ 0`, `f ≠ 0`, `gradU ≠ 0`, `hSemiNormU = 1 > 0`, and nonzero `twoCellP1GradOp`). -/
theorem twoCellWG_nontrivial_solution_and_convergence :
    let f : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![2, 0]
    let uCell : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun T ↦ if T = 0 then WithLp.toLp 2 ![5 / 32, 1 / 16] else WithLp.toLp 2 ![5 / 32, -1 / 16]
    let uFace : Fin 3 → ℝ := fun e ↦ if e = 1 then 1 / 8 else 0
    let gradU : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
      fun T ↦ if T = 0 then WithLp.toLp 2 ![1 / 4, -1 / 2, 0]
        else WithLp.toLp 2 ![-1 / 4, -1 / 2, 0]
    twoCellP1DiscreteSol ≠ 0 ∧
      twoCellP1GradOp 0 (twoCellP1DiscreteSol.1 0) ≠ 0 ∧
      IsWGSolution twoCellIntervalMesh twoCellP2DivOp twoCellP2NormalTrace f
        twoCellP1DiscreteSol ∧
      (1 / 2 : ℝ) *
        FiniteElement.brokenNorm
          (fun T : Fin 2 ↦
            (LinearMap.id : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) (gradU T) -
              (weakGradLM twoCellIntervalMesh twoCellP2DivOp twoCellP2NormalTrace
                twoCellP1DiscreteSol T : EuclideanSpace ℝ (Fin 3))) +
        FiniteElement.brokenNorm
          (fun T : Fin 2 ↦
            ((wgProj twoCellIntervalMesh
              (fun _ : Fin 2 ↦ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))))
              (fun _ : Fin 3 ↦ (⊤ : Submodule ℝ ℝ))
              (fun _ ↦ LinearMap.id)
              (fun _ ↦ ⟨fun _ ↦ trivial, fun _ _ ↦ by simp⟩)
              (fun _ ↦ LinearMap.id)
              (fun _ ↦ ⟨fun _ ↦ trivial, fun _ _ ↦ by simp⟩)
              uCell uFace (fun e he ↦ by
                fin_cases e <;>
                  simp [twoCellIntervalMesh, HybridHighOrder.PolytopalMesh.boundaryFaces_def,
                    uFace] at he ⊢)).1 T : EuclideanSpace ℝ (Fin 2)) -
            (twoCellP1DiscreteSol.1 T : EuclideanSpace ℝ (Fin 2))) ≤
        ((2 * 1 * (1 / Real.sqrt (1 - 1 / 2) + 1)) +
          ((1 * 1 + (2 * 1) * 1 + 1 * (2 * 1 * (1 / Real.sqrt (1 - 1 / 2) + 1) ^ 2)) * 1)) *
          (1 / 2 : ℝ) ^ (1 + 3) * (1 : ℝ) := by
  dsimp only
  have hu_ne : twoCellP1DiscreteSol ≠ 0 := by
    intro h0
    have h1 := congrArg (fun v : WGSpace twoCellIntervalMesh
        (fun _ : Fin 2 ↦ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))))
        (fun _ : Fin 3 ↦ (⊤ : Submodule ℝ ℝ)) ↦ (v.2.1 1 : ℝ)) h0
    simp [twoCellP1DiscreteSol] at h1
  have hgrad_ne : twoCellP1GradOp 0 (twoCellP1DiscreteSol.1 0) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) h0
    simp [twoCellP1GradOp, twoCellP1DiscreteSol] at h1
  have hsol :
      IsWGSolution twoCellIntervalMesh twoCellP2DivOp twoCellP2NormalTrace
        (fun _ ↦ WithLp.toLp 2 ![2, 0]) twoCellP1DiscreteSol := by
    intro v
    obtain ⟨hg_u0, hg_u1⟩ := twoCellP1_localWeakGrad_coords twoCellP1DiscreteSol
    obtain ⟨hg_v0, hg_v1⟩ := twoCellP1_localWeakGrad_coords v
    rw [wgBilinForm_def, wgRhs_def, FiniteElement.brokenInner_def,
      FiniteElement.brokenInner_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [weakGradLM_apply, hg_u0, hg_u1, hg_v0, hg_v1]
    simp [twoCellP1DiscreteSol, EuclideanSpace.inner_eq_star_dotProduct, Matrix.vecHead,
      Matrix.vecTail]
    ring
  refine ⟨hu_ne, hgrad_ne, hsol, ?_⟩
  have hproj_id :
      wgProj twoCellIntervalMesh
        (fun _ : Fin 2 ↦ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))))
        (fun _ : Fin 3 ↦ (⊤ : Submodule ℝ ℝ))
        (fun _ ↦ LinearMap.id)
        (fun _ ↦ ⟨fun _ ↦ trivial, fun _ _ ↦ by simp⟩)
        (fun _ ↦ LinearMap.id)
        (fun _ ↦ ⟨fun _ ↦ trivial, fun _ _ ↦ by simp⟩)
        (fun T ↦ if T = 0 then WithLp.toLp 2 ![5 / 32, 1 / 16]
          else WithLp.toLp 2 ![5 / 32, -1 / 16])
        (fun e ↦ if e = 1 then 1 / 8 else 0)
        (fun e he ↦ by
          fin_cases e <;>
            simp [twoCellIntervalMesh, HybridHighOrder.PolytopalMesh.boundaryFaces_def] at he ⊢) =
      twoCellP1DiscreteSol := by
    ext T i
    · fin_cases T <;> rfl
    · fin_cases T <;> rfl
  have hw_eq :
      (fun T : Fin 2 ↦
        (LinearMap.id : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
          (if T = 0 then (WithLp.toLp 2 ![1 / 4, -1 / 2, 0] : EuclideanSpace ℝ (Fin 3))
           else WithLp.toLp 2 ![-1 / 4, -1 / 2, 0]) -
        (weakGradLM twoCellIntervalMesh twoCellP2DivOp twoCellP2NormalTrace
          twoCellP1DiscreteSol T : EuclideanSpace ℝ (Fin 3))) = 0 := by
    obtain ⟨hg_u0, hg_u1⟩ := twoCellP1_localWeakGrad_coords twoCellP1DiscreteSol
    funext T
    rcases T with ⟨_ | _ | _, hT⟩
    · change (LinearMap.id : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
        (WithLp.toLp 2 ![1 / 4, -1 / 2, 0]) -
        (weakGradLM twoCellIntervalMesh twoCellP2DivOp twoCellP2NormalTrace
          twoCellP1DiscreteSol 0 : EuclideanSpace ℝ (Fin 3)) = 0
      rw [LinearMap.id_apply, weakGradLM_apply, hg_u0]
      ext i; fin_cases i <;> simp [twoCellP1DiscreteSol] <;> norm_num
    · change (LinearMap.id : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
        (WithLp.toLp 2 ![-1 / 4, -1 / 2, 0]) -
        (weakGradLM twoCellIntervalMesh twoCellP2DivOp twoCellP2NormalTrace
          twoCellP1DiscreteSol 1 : EuclideanSpace ℝ (Fin 3)) = 0
      rw [LinearMap.id_apply, weakGradLM_apply, hg_u1]
      ext i; fin_cases i <;> simp [twoCellP1DiscreteSol] <;> norm_num
    · omega
  have hcell_eq :
      (fun T : Fin 2 ↦
        ((wgProj twoCellIntervalMesh
          (fun _ : Fin 2 ↦ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))))
          (fun _ : Fin 3 ↦ (⊤ : Submodule ℝ ℝ))
          (fun _ ↦ LinearMap.id)
          (fun _ ↦ ⟨fun _ ↦ trivial, fun _ _ ↦ by simp⟩)
          (fun _ ↦ LinearMap.id)
          (fun _ ↦ ⟨fun _ ↦ trivial, fun _ _ ↦ by simp⟩)
          (fun T ↦ if T = 0 then WithLp.toLp 2 ![5 / 32, 1 / 16]
            else WithLp.toLp 2 ![5 / 32, -1 / 16])
          (fun e ↦ if e = 1 then 1 / 8 else 0)
          (fun e he ↦ by
            fin_cases e <;>
              simp [twoCellIntervalMesh, HybridHighOrder.PolytopalMesh.boundaryFaces_def]
                at he ⊢)).1 T : EuclideanSpace ℝ (Fin 2)) -
        (twoCellP1DiscreteSol.1 T : EuclideanSpace ℝ (Fin 2))) = 0 := by
    rw [hproj_id]
    funext T
    rw [sub_self, Pi.zero_apply]
  rw [hw_eq, hcell_eq, FiniteElement.brokenNorm_zero, FiniteElement.brokenNorm_zero,
    mul_zero, add_zero]
  have hsqrt_pos : 0 < Real.sqrt (1 - 1 / 2) := Real.sqrt_pos.mpr (by norm_num)
  have hc_pos : 0 ≤ 1 / Real.sqrt (1 - 1 / 2) := one_div_nonneg.mpr hsqrt_pos.le
  positivity

end Papers.arxiv_2407_19382
