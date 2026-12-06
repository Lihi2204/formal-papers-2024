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
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Analytical Benchmark Solutions and Non-Degenerate WG Realization (Section 4)

This module formalizes the two analytical Poisson benchmark solutions from Section 4 of
Ran Zhang and Shangyou Zhang, *Convergent finite elements on arbitrary meshes, the WG method*
(`arXiv:2407.19382`, equations `(4.1)` and `(4.2)`) and constructs a concrete,
non-degenerate two-cell Legendre $P_4/P_1$ and $P_3/P_2$ Weak Galerkin realization with
genuine non-identity $L^2$ projections (`projCell ≠ id`, `projVec ≠ id`), nonzero source
`f ≠ 0`, nonzero discrete solution `u_h ≠ 0`, nonzero discretization errors, and direct
instantiations of Lemma 2.1, Lemma 2.2 (`eq_zero_of_weakGrad_eq_zero`), and Theorem 3.1
(`theorem_3_1_convergence`).

## Main declarations

* `Papers.arxiv_2407_19382.manufacturedSol2D`,
  `Papers.arxiv_2407_19382.manufacturedRhs2D`,
  `Papers.arxiv_2407_19382.neg_laplacian_manufacturedSol2D`:
  exact 2D Poisson benchmark `u(x, y) = 2^4 (x - x^2)(y - y^2)` on `(0, 1)^2` (`(4.1)`).
* `Papers.arxiv_2407_19382.manufacturedSol3D`,
  `Papers.arxiv_2407_19382.manufacturedRhs3D`,
  `Papers.arxiv_2407_19382.neg_laplacian_manufacturedSol3D`:
  exact 3D Poisson benchmark `u(x, y, z) = 2^6 (x - x^2)(y - y^2)(z - z^2)` on `(0, 1)^3`
  (`(4.2)`).
* `Papers.arxiv_2407_19382.WeightedLegendreVec`,
  `Papers.arxiv_2407_19382.twoCellIntervalMesh`,
  `Papers.arxiv_2407_19382.twoCellP1_existsUnique_solution`,
  `Papers.arxiv_2407_19382.twoCellWG_nontrivial_solution_and_convergence`:
  non-degenerate two-cell Legendre $P_1(T)$ / $P_2(T)$ WG realization directly invoking
  `eq_zero_of_weakGrad_eq_zero` and `theorem_3_1_convergence`.

## Source correspondence

* `max_angle.tex` (`arXiv:2407.19382`, Section 4):
  * Equation `(4.1)` (`max_angle.tex:391-396`): `manufacturedSol2D`, `manufacturedRhs2D`,
    `neg_laplacian_manufacturedSol2D`.
  * Equation `(4.2)` (`max_angle.tex:485-490`): `manufacturedSol3D`, `manufacturedRhs3D`,
    `neg_laplacian_manufacturedSol3D`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_19382

open scoped InnerProductSpace

/-! ### 1. Analytical 2D Poisson Solution on `(0, 1)^2` (`(4.1)`) -/

/-- Exact 2D Poisson solution `u(x, y) = 2^4 (x - x^2)(y - y^2)` from `(4.1)`. -/
def manufacturedSol2D (x y : ℝ) : ℝ :=
  2 ^ 4 * (x - x ^ 2) * (y - y ^ 2)

/-- Right-hand side `f(x, y) = 2^5 (y - y^2 + x - x^2)` for the 2D benchmark (`(4.1)`). -/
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

/-- Exact PDE verification `-Δ u = f` for the 2D manufactured solution `(4.1)`. -/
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

/-! ### 2. Analytical 3D Poisson Solution on `(0, 1)^3` (`(4.2)`) -/

/-- Exact 3D Poisson solution `u(x, y, z) = 2^6 (x - x^2)(y - y^2)(z - z^2)` from `(4.2)`. -/
def manufacturedSol3D (x y z : ℝ) : ℝ :=
  2 ^ 6 * (x - x ^ 2) * (y - y ^ 2) * (z - z ^ 2)

/-- Right-hand side `f(x, y, z) = 2^7 ((y - y^2 + x - x^2)(z - z^2) + (x - x^2)(y - y^2))`
for the 3D benchmark (`(4.2)`). -/
def manufacturedRhs3D (x y z : ℝ) : ℝ :=
  2 ^ 7 * ((y - y ^ 2 + x - x ^ 2) * (z - z ^ 2) + (x - x ^ 2) * (y - y ^ 2))

/-- Homogeneous Dirichlet boundary values of `manufacturedSol3D` on `∂((0, 1)^3)`. -/
theorem manufacturedSol3D_boundary_zero (x y z : ℝ) :
    manufacturedSol3D 0 y z = 0 ∧ manufacturedSol3D 1 y z = 0 ∧
      manufacturedSol3D x 0 z = 0 ∧ manufacturedSol3D x 1 z = 0 ∧
      manufacturedSol3D x y 0 = 0 ∧ manufacturedSol3D x y 1 = 0 := by
  simp [manufacturedSol3D]

/-- Exact PDE verification `-Δ u = f` for the 3D manufactured solution `(4.2)`. -/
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
`T₁ = [1/2, 1]`, interface `e₁ = {1/2}`, and boundary faces `e₀ = {0}`, `e₂ = {1}`. -/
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

/-- Legendre $L^2(T)$ weight `1 / (2 * (2 * i + 1))` on an interval element `T` of length `1/2`. -/
def legWeight (i : ℕ) : ℝ := 1 / (2 * (2 * (i : ℝ) + 1))

theorem legWeight_pos (i : ℕ) : 0 < legWeight i := by
  unfold legWeight; positivity

/-- Polynomial vector on an interval of length `1/2` in the first `n` Legendre modes
`{P_0, ..., P_{n-1}}`, equipped with the exact $L^2(T)$ inner product. -/
@[ext]
structure WeightedLegendreVec (n : ℕ) where
  /-- Coefficients in the orthogonal Legendre polynomial basis. -/
  coeff : Fin n → ℝ

namespace WeightedLegendreVec

instance instZero (n : ℕ) : Zero (WeightedLegendreVec n) := ⟨⟨0⟩⟩
instance instAdd (n : ℕ) : Add (WeightedLegendreVec n) :=
  ⟨fun u v ↦ ⟨u.coeff + v.coeff⟩⟩
instance instNeg (n : ℕ) : Neg (WeightedLegendreVec n) := ⟨fun u ↦ ⟨-u.coeff⟩⟩
instance instSub (n : ℕ) : Sub (WeightedLegendreVec n) :=
  ⟨fun u v ↦ ⟨u.coeff - v.coeff⟩⟩
instance instSMul (n : ℕ) : SMul ℝ (WeightedLegendreVec n) :=
  ⟨fun c u ↦ ⟨c • u.coeff⟩⟩

@[simp] theorem coeff_zero (n : ℕ) : (0 : WeightedLegendreVec n).coeff = 0 := by rfl
@[simp] theorem coeff_add {n : ℕ} (u v : WeightedLegendreVec n) :
    (u + v).coeff = u.coeff + v.coeff := by rfl
@[simp] theorem coeff_neg {n : ℕ} (u : WeightedLegendreVec n) :
    (-u).coeff = -u.coeff := by rfl
@[simp] theorem coeff_sub {n : ℕ} (u v : WeightedLegendreVec n) :
    (u - v).coeff = u.coeff - v.coeff := by rfl
@[simp] theorem coeff_smul {n : ℕ} (c : ℝ) (u : WeightedLegendreVec n) :
    (c • u).coeff = c • u.coeff := by rfl

instance instAddCommGroup (n : ℕ) : AddCommGroup (WeightedLegendreVec n) where
  add_assoc u v w := WeightedLegendreVec.ext (add_assoc u.coeff v.coeff w.coeff)
  zero_add u := WeightedLegendreVec.ext (zero_add u.coeff)
  add_zero u := WeightedLegendreVec.ext (add_zero u.coeff)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel u := WeightedLegendreVec.ext (neg_add_cancel u.coeff)
  add_comm u v := WeightedLegendreVec.ext (add_comm u.coeff v.coeff)
  sub_eq_add_neg u v := WeightedLegendreVec.ext (sub_eq_add_neg u.coeff v.coeff)

instance instModule (n : ℕ) : Module ℝ (WeightedLegendreVec n) where
  one_smul u := WeightedLegendreVec.ext (one_smul ℝ u.coeff)
  mul_smul c₁ c₂ u := WeightedLegendreVec.ext (mul_smul c₁ c₂ u.coeff)
  smul_zero c := WeightedLegendreVec.ext (smul_zero c)
  smul_add c u v := WeightedLegendreVec.ext (smul_add c u.coeff v.coeff)
  add_smul c₁ c₂ u := WeightedLegendreVec.ext (add_smul c₁ c₂ u.coeff)
  zero_smul u := WeightedLegendreVec.ext (zero_smul ℝ u.coeff)

/-- Linear equivalence to `Fin n → ℝ`. -/
def toPiEquiv (n : ℕ) : WeightedLegendreVec n ≃ₗ[ℝ] (Fin n → ℝ) where
  toFun u := u.coeff
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instFiniteDimensional (n : ℕ) : FiniteDimensional ℝ (WeightedLegendreVec n) :=
  (toPiEquiv n).symm.finiteDimensional

/-- Exact $L^2(T)$ Legendre inner product core on `WeightedLegendreVec n`. -/
@[instance_reducible]
def core (n : ℕ) : InnerProductSpace.Core ℝ (WeightedLegendreVec n) where
  inner u v := ∑ i : Fin n, legWeight i * (u.coeff i * v.coeff i)
  conj_inner_symm u v := by
    simp only [RCLike.conj_to_real]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real]
    exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg (legWeight_pos i).le (mul_self_nonneg _)
  definite u hu := by
    have h0 : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        legWeight i * (u.coeff i * u.coeff i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun (i : Fin n) _ ↦
        mul_nonneg (legWeight_pos i).le (mul_self_nonneg _)).mp hu
    ext i
    have hi := h0 i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hi with hw | hsq
    · exact absurd hw (legWeight_pos i).ne'
    · exact mul_self_eq_zero.mp hsq
  add_left u v w := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change legWeight i * ((u.coeff i + v.coeff i) * w.coeff i) = _
    ring
  smul_left u v c := by
    simp only [RCLike.conj_to_real, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change legWeight i * ((c * u.coeff i) * v.coeff i) = _
    ring

instance instNormedAddCommGroup (n : ℕ) : NormedAddCommGroup (WeightedLegendreVec n) :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := core n)

instance instInnerProductSpace (n : ℕ) : InnerProductSpace ℝ (WeightedLegendreVec n) :=
  InnerProductSpace.ofCore (core n).toCore

theorem inner_eq (n : ℕ) (u v : WeightedLegendreVec n) :
    ⟪u, v⟫_ℝ = ∑ i : Fin n, legWeight i * (u.coeff i * v.coeff i) := by rfl

end WeightedLegendreVec

private lemma inner_leg5 (u v : WeightedLegendreVec 5) :
    ⟪u, v⟫_ℝ =
      u.coeff 0 * v.coeff 0 / 2 + u.coeff 1 * v.coeff 1 / 6 +
        u.coeff 2 * v.coeff 2 / 10 + u.coeff 3 * v.coeff 3 / 14 +
        u.coeff 4 * v.coeff 4 / 18 := by
  rw [WeightedLegendreVec.inner_eq, Fin.sum_univ_five]
  simp only [legWeight, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num; ring

private lemma inner_leg4 (u v : WeightedLegendreVec 4) :
    ⟪u, v⟫_ℝ =
      u.coeff 0 * v.coeff 0 / 2 + u.coeff 1 * v.coeff 1 / 6 +
        u.coeff 2 * v.coeff 2 / 10 + u.coeff 3 * v.coeff 3 / 14 := by
  rw [WeightedLegendreVec.inner_eq, Fin.sum_univ_four]
  simp only [legWeight, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num; ring

/-- Submodule `P_1(T) ≤ P_4(T)` (modes 2, 3, 4 vanish). -/
def legPKCell (_T : Fin 2) : Submodule ℝ (WeightedLegendreVec 5) where
  carrier := { p | p.coeff 2 = 0 ∧ p.coeff 3 = 0 ∧ p.coeff 4 = 0 }
  zero_mem' := ⟨rfl, rfl, rfl⟩
  add_mem' {a b} ha hb :=
    ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1], by simp [ha.2.2, hb.2.2]⟩
  smul_mem' c {a} ha :=
    ⟨by simp [ha.1], by simp [ha.2.1], by simp [ha.2.2]⟩

theorem mem_legPKCell_iff {T : Fin 2} {p : WeightedLegendreVec 5} :
    p ∈ legPKCell T ↔ p.coeff 2 = 0 ∧ p.coeff 3 = 0 ∧ p.coeff 4 = 0 := Iff.rfl

/-- Submodule `P_2(T) ≤ P_3(T)` (mode 3 vanishes). -/
def legPK1Vec (_T : Fin 2) : Submodule ℝ (WeightedLegendreVec 4) where
  carrier := { q | q.coeff 3 = 0 }
  zero_mem' := rfl
  add_mem' {a b} ha hb := by change a.coeff 3 + b.coeff 3 = 0; rw [ha, hb, add_zero]
  smul_mem' c {a} ha := by change c * a.coeff 3 = 0; rw [ha, mul_zero]

theorem mem_legPK1Vec_iff {T : Fin 2} {q : WeightedLegendreVec 4} :
    q ∈ legPK1Vec T ↔ q.coeff 3 = 0 := Iff.rfl

/-- Exact derivative `d/dx = 4 d/dξ` from `P_4(T)` (`WeightedLegendreVec 5`) to `P_3(T)`
(`WeightedLegendreVec 4`) on an interval element of length `1/2`. -/
def legDeriv5To4 : WeightedLegendreVec 5 →ₗ[ℝ] WeightedLegendreVec 4 where
  toFun a :=
    ⟨![4 * (a.coeff 1 + a.coeff 3), 12 * (a.coeff 2 + a.coeff 4),
      20 * a.coeff 3, 28 * a.coeff 4]⟩
  map_add' a b := by
    ext i; fin_cases i
    · change 4 * ((a.coeff 1 + b.coeff 1) + (a.coeff 3 + b.coeff 3)) =
        4 * (a.coeff 1 + a.coeff 3) + 4 * (b.coeff 1 + b.coeff 3); ring
    · change 12 * ((a.coeff 2 + b.coeff 2) + (a.coeff 4 + b.coeff 4)) =
        12 * (a.coeff 2 + a.coeff 4) + 12 * (b.coeff 2 + b.coeff 4); ring
    · change 20 * (a.coeff 3 + b.coeff 3) = 20 * a.coeff 3 + 20 * b.coeff 3; ring
    · change 28 * (a.coeff 4 + b.coeff 4) = 28 * a.coeff 4 + 28 * b.coeff 4; ring
  map_smul' r a := by
    ext i; fin_cases i
    · change 4 * (r * a.coeff 1 + r * a.coeff 3) = r * (4 * (a.coeff 1 + a.coeff 3)); ring
    · change 12 * (r * a.coeff 2 + r * a.coeff 4) = r * (12 * (a.coeff 2 + a.coeff 4)); ring
    · change 20 * (r * a.coeff 3) = r * (20 * a.coeff 3); ring
    · change 28 * (r * a.coeff 4) = r * (28 * a.coeff 4); ring

/-- Exact derivative `d/dx = 4 d/dξ` from `P_3(T)` (`WeightedLegendreVec 4`) to `P_4(T)`
(`WeightedLegendreVec 5`) on an interval element of length `1/2`. -/
def legDeriv4To5 : WeightedLegendreVec 4 →ₗ[ℝ] WeightedLegendreVec 5 where
  toFun q := ⟨![4 * (q.coeff 1 + q.coeff 3), 12 * q.coeff 2, 20 * q.coeff 3, 0, 0]⟩
  map_add' q r := by
    ext i; fin_cases i
    · change 4 * ((q.coeff 1 + r.coeff 1) + (q.coeff 3 + r.coeff 3)) =
        4 * (q.coeff 1 + q.coeff 3) + 4 * (r.coeff 1 + r.coeff 3); ring
    · change 12 * (q.coeff 2 + r.coeff 2) = 12 * q.coeff 2 + 12 * r.coeff 2; ring
    · change 20 * (q.coeff 3 + r.coeff 3) = 20 * q.coeff 3 + 20 * r.coeff 3; ring
    · change (0 : ℝ) = 0 + 0; ring
    · change (0 : ℝ) = 0 + 0; ring
  map_smul' r q := by
    ext i; fin_cases i
    · change 4 * (r * q.coeff 1 + r * q.coeff 3) = r * (4 * (q.coeff 1 + q.coeff 3)); ring
    · change 12 * (r * q.coeff 2) = r * (12 * q.coeff 2); ring
    · change 20 * (r * q.coeff 3) = r * (20 * q.coeff 3); ring
    · change (0 : ℝ) = r * 0; ring
    · change (0 : ℝ) = r * 0; ring

/-- Left endpoint evaluation `u(-1) = ∑_i (-1)^i u_i`. -/
def legEvalLeft {n : ℕ} : WeightedLegendreVec n →ₗ[ℝ] ℝ where
  toFun u := ∑ i : Fin n, ((-1 : ℝ) ^ (i : ℕ)) * u.coeff i
  map_add' u v := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ((-1 : ℝ) ^ (i : ℕ)) * (u.coeff i + v.coeff i) = _
    ring
  map_smul' r u := by
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ((-1 : ℝ) ^ (i : ℕ)) * (r * u.coeff i) = _
    ring

/-- Right endpoint evaluation `u(+1) = ∑_i u_i`. -/
def legEvalRight {n : ℕ} : WeightedLegendreVec n →ₗ[ℝ] ℝ where
  toFun u := ∑ i : Fin n, u.coeff i
  map_add' u v := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ rfl
  map_smul' r u := by
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ rfl

private lemma legEvalLeft_5 (u : WeightedLegendreVec 5) :
    legEvalLeft u = u.coeff 0 - u.coeff 1 + u.coeff 2 - u.coeff 3 + u.coeff 4 := by
  simp only [legEvalLeft, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_five, Fin.val_zero,
    Fin.val_one, Fin.val_two]
  norm_num; ring

private lemma legEvalRight_5 (u : WeightedLegendreVec 5) :
    legEvalRight u = u.coeff 0 + u.coeff 1 + u.coeff 2 + u.coeff 3 + u.coeff 4 := by
  simp only [legEvalRight, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_five]

private lemma legEvalLeft_4 (u : WeightedLegendreVec 4) :
    legEvalLeft u = u.coeff 0 - u.coeff 1 + u.coeff 2 - u.coeff 3 := by
  simp only [legEvalLeft, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_four, Fin.val_zero,
    Fin.val_one, Fin.val_two]
  norm_num; ring

private lemma legEvalRight_4 (u : WeightedLegendreVec 4) :
    legEvalRight u = u.coeff 0 + u.coeff 1 + u.coeff 2 + u.coeff 3 := by
  simp only [legEvalRight, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_four]

private lemma leg_ibp (p : WeightedLegendreVec 5) (q : WeightedLegendreVec 4) :
    ⟪legDeriv5To4 p, q⟫_ℝ + ⟪p, legDeriv4To5 q⟫_ℝ =
      legEvalRight p * legEvalRight q - legEvalLeft p * legEvalLeft q := by
  rw [inner_leg4, inner_leg5, legEvalRight_5, legEvalRight_4, legEvalLeft_5, legEvalLeft_4]
  simp [legDeriv5To4, legDeriv4To5]
  ring

/-- Cell gradient `P_1(T) →ₗ[ℝ] P_3(T)` on `twoCellIntervalMesh`. -/
def twoCellP1GradOp (_T : Fin 2) : legPKCell _T →ₗ[ℝ] WeightedLegendreVec 4 :=
  legDeriv5To4.comp (legPKCell _T).subtype

/-- Cell divergence `P_2(T) →ₗ[ℝ] P_4(T)` on `twoCellIntervalMesh`. -/
def twoCellP2DivOp (_T : Fin 2) : legPK1Vec _T →ₗ[ℝ] WeightedLegendreVec 5 :=
  legDeriv4To5.comp (legPK1Vec _T).subtype

/-- Endpoint scalar trace `P_1(T) →ₗ[ℝ] ℝ` on `twoCellIntervalMesh`. -/
def twoCellP1ScalarTrace (T : Fin 2) (e : Fin 3) : legPKCell T →ₗ[ℝ] ℝ where
  toFun p :=
    if T = 0 then (if e = 0 then legEvalLeft p.1 else if e = 1 then legEvalRight p.1 else 0)
    else (if e = 1 then legEvalLeft p.1 else if e = 2 then legEvalRight p.1 else 0)
  map_add' p q := by
    fin_cases T <;> fin_cases e <;> simp
  map_smul' r p := by
    fin_cases T <;> fin_cases e <;> simp

/-- Full-space outward normal flux trace `P_3(T) →ₗ[ℝ] ℝ` on `twoCellIntervalMesh`. -/
def twoCellP2NormalTraceH1 (T : Fin 2) (e : Fin 3) : WeightedLegendreVec 4 →ₗ[ℝ] ℝ where
  toFun q :=
    if T = 0 then (if e = 0 then -legEvalLeft q else if e = 1 then legEvalRight q else 0)
    else (if e = 1 then -legEvalLeft q else if e = 2 then legEvalRight q else 0)
  map_add' q r := by
    have hT : T = 0 ∨ T = 1 :=
      match T with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
    rcases hT with rfl | rfl <;> fin_cases e
    · change -legEvalLeft (q + r) = -legEvalLeft q + -legEvalLeft r; rw [map_add]; ring
    · change legEvalRight (q + r) = legEvalRight q + legEvalRight r; rw [map_add]
    · change (0 : ℝ) = 0 + 0; ring
    · change (0 : ℝ) = 0 + 0; ring
    · change -legEvalLeft (q + r) = -legEvalLeft q + -legEvalLeft r; rw [map_add]; ring
    · change legEvalRight (q + r) = legEvalRight q + legEvalRight r; rw [map_add]
  map_smul' r q := by
    fin_cases T <;> fin_cases e <;> simp

/-- Subspace outward normal flux trace `P_2(T) →ₗ[ℝ] ℝ` on `twoCellIntervalMesh`. -/
def twoCellP2NormalTrace (T : Fin 2) (e : Fin 3) : legPK1Vec T →ₗ[ℝ] ℝ :=
  (twoCellP2NormalTraceH1 T e).comp (legPK1Vec T).subtype

/-- Genuine non-identity $L^2$-projection `P_4(T) → P_1(T)`. -/
def legProjCell (_T : Fin 2) : WeightedLegendreVec 5 →ₗ[ℝ] WeightedLegendreVec 5 where
  toFun p := ⟨![p.coeff 0, p.coeff 1, 0, 0, 0]⟩
  map_add' a b := by ext i; fin_cases i <;> simp
  map_smul' r a := by ext i; fin_cases i <;> simp

/-- Genuine non-identity $L^2$-projection `P_3(T) → P_2(T)`. -/
def legProjVec (_T : Fin 2) : WeightedLegendreVec 4 →ₗ[ℝ] WeightedLegendreVec 4 where
  toFun q := ⟨![q.coeff 0, q.coeff 1, q.coeff 2, 0]⟩
  map_add' a b := by ext i; fin_cases i <;> simp
  map_smul' r a := by ext i; fin_cases i <;> simp

/-- 1D BDM interpolant `P_3(T) → P_2(T)` preserving interior constant moments and both
endpoint values (`q_0 + (q_1 + q_3) ξ + q_2 P_2(ξ)`). -/
def legBDMInterp (_T : Fin 2) : WeightedLegendreVec 4 →ₗ[ℝ] WeightedLegendreVec 4 where
  toFun q := ⟨![q.coeff 0, q.coeff 1 + q.coeff 3, q.coeff 2, 0]⟩
  map_add' a b := by
    ext i; fin_cases i
    · change a.coeff 0 + b.coeff 0 = a.coeff 0 + b.coeff 0; ring
    · change (a.coeff 1 + b.coeff 1) + (a.coeff 3 + b.coeff 3) =
        (a.coeff 1 + a.coeff 3) + (b.coeff 1 + b.coeff 3); ring
    · change a.coeff 2 + b.coeff 2 = a.coeff 2 + b.coeff 2; ring
    · change (0 : ℝ) = 0 + 0; ring
  map_smul' r a := by
    ext i; fin_cases i
    · change r * a.coeff 0 = r * a.coeff 0; ring
    · change r * a.coeff 1 + r * a.coeff 3 = r * (a.coeff 1 + a.coeff 3); ring
    · change r * a.coeff 2 = r * a.coeff 2; ring
    · change (0 : ℝ) = r * 0; ring

lemma legProjCell_isLocalL2Proj (T : Fin 2) :
    FiniteElement.IsLocalL2Proj (legPKCell T) (legProjCell T) := by
  refine ⟨fun p ↦ mem_legPKCell_iff.mpr ⟨rfl, rfl, rfl⟩, fun p r hr ↦ ?_⟩
  rw [inner_leg5]
  rcases mem_legPKCell_iff.mp hr with ⟨hr2, hr3, hr4⟩
  have hc0 : (legProjCell T p - p).coeff 0 = 0 := sub_self (p.coeff 0)
  have hc1 : (legProjCell T p - p).coeff 1 = 0 := sub_self (p.coeff 1)
  rw [hc0, hc1, hr2, hr3, hr4]
  ring

lemma legProjVec_isLocalL2Proj (T : Fin 2) :
    FiniteElement.IsLocalL2Proj (legPK1Vec T) (legProjVec T) := by
  refine ⟨fun q ↦ mem_legPK1Vec_iff.mpr rfl, fun q r hr ↦ ?_⟩
  rw [inner_leg4]
  have hr3 : r.coeff 3 = 0 := mem_legPK1Vec_iff.mp hr
  have hc0 : (legProjVec T q - q).coeff 0 = 0 := sub_self (q.coeff 0)
  have hc1 : (legProjVec T q - q).coeff 1 = 0 := sub_self (q.coeff 1)
  have hc2 : (legProjVec T q - q).coeff 2 = 0 := sub_self (q.coeff 2)
  rw [hc0, hc1, hc2, hr3]
  ring

lemma legProjFace_isLocalL2Proj (_e : Fin 3) :
    FiniteElement.IsLocalL2Proj (⊤ : Submodule ℝ ℝ) LinearMap.id :=
  ⟨fun _ ↦ trivial, fun _ _ _ ↦ by simp⟩

private lemma legBDM_isInterpolant :
    IsBDMInterpolant (PKCell := legPKCell) (PK1Vec := legPK1Vec)
      (PK1Face := fun _ : Fin 3 ↦ (⊤ : Submodule ℝ ℝ))
      twoCellIntervalMesh twoCellP1GradOp twoCellP2NormalTrace twoCellP2NormalTraceH1
      legBDMInterp := by
  rw [isBDMInterpolant_iff]
  intro T w
  refine ⟨mem_legPK1Vec_iff.mpr rfl, fun p ↦ ?_, fun e _ g ↦ ?_⟩
  · rw [inner_leg4]
    rcases mem_legPKCell_iff.mp p.2 with ⟨hp2, hp3, hp4⟩
    have hw0 : (legBDMInterp T w - w).coeff 0 = 0 := sub_self (w.coeff 0)
    have hg1 : (twoCellP1GradOp T p).coeff 1 = 0 := by
      simp [twoCellP1GradOp, legDeriv5To4, hp2, hp4]
    have hg2 : (twoCellP1GradOp T p).coeff 2 = 0 := by
      simp [twoCellP1GradOp, legDeriv5To4, hp3]
    have hg3 : (twoCellP1GradOp T p).coeff 3 = 0 := by
      simp [twoCellP1GradOp, legDeriv5To4, hp4]
    rw [hw0, hg1, hg2, hg3]
    ring
  · have hleft : legEvalLeft (legBDMInterp T w) = legEvalLeft w := by
      rw [legEvalLeft_4, legEvalLeft_4]
      simp [legBDMInterp]; ring
    have hright : legEvalRight (legBDMInterp T w) = legEvalRight w := by
      rw [legEvalRight_4, legEvalRight_4]
      simp [legBDMInterp]; ring
    have htr : twoCellP2NormalTrace T e ⟨legBDMInterp T w, mem_legPK1Vec_iff.mpr rfl⟩ =
        twoCellP2NormalTraceH1 T e w := by
      have hT : T = 0 ∨ T = 1 :=
        match T with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
      rcases hT with rfl | rfl <;> fin_cases e
      · simp [twoCellP2NormalTrace, twoCellP2NormalTraceH1, hleft]
      · simp [twoCellP2NormalTrace, twoCellP2NormalTraceH1, hright]
      · simp [twoCellP2NormalTrace, twoCellP2NormalTraceH1]
      · simp [twoCellP2NormalTrace, twoCellP2NormalTraceH1]
      · simp [twoCellP2NormalTrace, twoCellP2NormalTraceH1, hleft]
      · simp [twoCellP2NormalTrace, twoCellP2NormalTraceH1, hright]
    simp [htr]

private lemma twoCellP1_ibp (T : Fin 2) (p : legPKCell T) (q : legPK1Vec T) :
    ⟪twoCellP1GradOp T p, (q : WeightedLegendreVec 4)⟫_ℝ +
        ⟪(p : WeightedLegendreVec 5), twoCellP2DivOp T q⟫_ℝ =
      ∑ e ∈ twoCellIntervalMesh.cellFaces T,
        ⟪twoCellP1ScalarTrace T e p, twoCellP2NormalTrace T e q⟫_ℝ := by
  have h := leg_ibp p.1 q.1
  fin_cases T <;>
    simpa [twoCellIntervalMesh, twoCellP1GradOp, twoCellP2DivOp, twoCellP1ScalarTrace,
      twoCellP2NormalTrace, twoCellP2NormalTraceH1,
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1),
      Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)] using by linarith

private lemma twoCellP1_localWeakGrad_coords
    (v : WGSpace twoCellIntervalMesh legPKCell (fun _ : Fin 3 ↦ (⊤ : Submodule ℝ ℝ))) :
    (localWeakGrad twoCellIntervalMesh twoCellP2DivOp twoCellP2NormalTrace v 0 :
      WeightedLegendreVec 4) =
      ⟨![2 * (v.2.1 1 : ℝ),
        6 * (v.2.1 1 : ℝ) - 12 * (v.1 0).1.coeff 0,
        10 * (v.2.1 1 : ℝ) - 20 * (v.1 0).1.coeff 1, 0]⟩ ∧
    (localWeakGrad twoCellIntervalMesh twoCellP2DivOp twoCellP2NormalTrace v 1 :
      WeightedLegendreVec 4) =
      ⟨![-2 * (v.2.1 1 : ℝ),
        6 * (v.2.1 1 : ℝ) - 12 * (v.1 1).1.coeff 0,
        -10 * (v.2.1 1 : ℝ) - 20 * (v.1 1).1.coeff 1, 0]⟩ := by
  have hb0 : (v.2.1 0 : ℝ) = 0 :=
    congrArg Subtype.val ((mem_wgBoundarySubmodule_iff.mp v.2.2) 0 (by decide))
  have hb2 : (v.2.1 2 : ℝ) = 0 :=
    congrArg Subtype.val ((mem_wgBoundarySubmodule_iff.mp v.2.2) 2 (by decide))
  refine ⟨?_, ?_⟩
  · have heq := eq_localWeakGrad_of_forall_inner_eq twoCellIntervalMesh twoCellP2DivOp
      twoCellP2NormalTrace v 0
      ⟨⟨![2 * (v.2.1 1 : ℝ),
        6 * (v.2.1 1 : ℝ) - 12 * (v.1 0).1.coeff 0,
        10 * (v.2.1 1 : ℝ) - 20 * (v.1 0).1.coeff 1, 0]⟩, mem_legPK1Vec_iff.mpr rfl⟩
      (fun q ↦ by
        have hq3 : q.1.coeff 3 = 0 := mem_legPK1Vec_iff.mp q.2
        rcases mem_legPKCell_iff.mp (v.1 0).2 with ⟨hp2, hp3, hp4⟩
        rw [inner_leg4, inner_leg5]
        simp [twoCellIntervalMesh, twoCellP2DivOp, twoCellP2NormalTrace,
          twoCellP2NormalTraceH1, legDeriv4To5, hb0, legEvalLeft_4, legEvalRight_4,
          hq3, hp2, hp3, hp4]
        ring)
    exact congrArg Subtype.val heq.symm
  · have heq := eq_localWeakGrad_of_forall_inner_eq twoCellIntervalMesh twoCellP2DivOp
      twoCellP2NormalTrace v 1
      ⟨⟨![-2 * (v.2.1 1 : ℝ),
        6 * (v.2.1 1 : ℝ) - 12 * (v.1 1).1.coeff 0,
        -10 * (v.2.1 1 : ℝ) - 20 * (v.1 1).1.coeff 1, 0]⟩, mem_legPK1Vec_iff.mpr rfl⟩
      (fun q ↦ by
        have hq3 : q.1.coeff 3 = 0 := mem_legPK1Vec_iff.mp q.2
        rcases mem_legPKCell_iff.mp (v.1 1).2 with ⟨hp2, hp3, hp4⟩
        rw [inner_leg4, inner_leg5]
        simp [twoCellIntervalMesh, twoCellP2DivOp, twoCellP2NormalTrace,
          twoCellP2NormalTraceH1, legDeriv4To5, hb2, legEvalLeft_4, legEvalRight_4,
          hq3, hp2, hp3, hp4]
        ring)
    exact congrArg Subtype.val heq.symm

/-- Local weak-gradient control `HasLocalWeakGradControl` with `γ = 1 / 2` on the
Legendre `P_1(T)` / `P_2(T)` two-cell WG space. -/
theorem twoCellP1_hasLocalWeakGradControl :
    HasLocalWeakGradControl (PKCell := legPKCell)
      (PK1Face := fun _ : Fin 3 ↦ (⊤ : Submodule ℝ ℝ))
      twoCellIntervalMesh twoCellP1GradOp twoCellP2DivOp twoCellP2NormalTrace (1 / 2) := by
  rw [hasLocalWeakGradControl_iff]
  intro v T
  obtain ⟨hg0, hg1⟩ := twoCellP1_localWeakGrad_coords v
  rw [← real_inner_self_eq_norm_sq (twoCellP1GradOp T (v.1 T)),
    ← real_inner_self_eq_norm_sq
      ((weakGradLM twoCellIntervalMesh twoCellP2DivOp twoCellP2NormalTrace v T :
        WeightedLegendreVec 4)),
    weakGradLM_apply, inner_leg4, inner_leg4]
  have hT : T = 0 ∨ T = 1 :=
    match T with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
  rcases hT with rfl | rfl
  · rw [hg0]
    rcases mem_legPKCell_iff.mp (v.1 0).2 with ⟨hp2, hp3, hp4⟩
    simp [twoCellP1GradOp, legDeriv5To4, hp2, hp3, hp4]
    linarith [sq_nonneg (6 * (v.2.1 1 : ℝ) - 10 * (v.1 0).1.coeff 1),
      sq_nonneg ((v.2.1 1 : ℝ) - 2 * (v.1 0).1.coeff 0),
      sq_nonneg ((v.1 0).1.coeff 1)]
  · rw [hg1]
    rcases mem_legPKCell_iff.mp (v.1 1).2 with ⟨hp2, hp3, hp4⟩
    simp [twoCellP1GradOp, legDeriv5To4, hp2, hp3, hp4]
    linarith [sq_nonneg (6 * (v.2.1 1 : ℝ) + 10 * (v.1 1).1.coeff 1),
      sq_nonneg ((v.2.1 1 : ℝ) - 2 * (v.1 1).1.coeff 0),
      sq_nonneg ((v.1 1).1.coeff 1)]

/-- Global weak-gradient control `HasWeakGradGradientBound` chained from
`lemma_2_1_grad_bound_of_uniform_local` on the Legendre `P_1(T)` / `P_2(T)` space. -/
theorem twoCellP1_hasWeakGradGradientBound :
    HasWeakGradGradientBound (PKCell := legPKCell)
      (PK1Face := fun _ : Fin 3 ↦ (⊤ : Submodule ℝ ℝ))
      twoCellIntervalMesh twoCellP1GradOp twoCellP2DivOp twoCellP2NormalTrace
      (1 / Real.sqrt (1 - 1 / 2)) :=
  lemma_2_1_grad_bound_of_uniform_local twoCellIntervalMesh twoCellP1GradOp twoCellP2DivOp
    twoCellP2NormalTrace (by norm_num) twoCellP1_hasLocalWeakGradControl

private lemma twoCellP1_normalLift (T : Fin 2) (e : Fin 3)
    (he : e ∈ twoCellIntervalMesh.cellFaces T) (g : ℝ) (_ : g ∈ (⊤ : Submodule ℝ ℝ)) :
    ∃ q : legPK1Vec T,
      twoCellP2NormalTrace T e q = g ∧
        ∀ e' ∈ twoCellIntervalMesh.cellFaces T, e' ≠ e →
          twoCellP2NormalTrace T e' q = 0 := by
  fin_cases T <;> fin_cases e <;> simp [twoCellIntervalMesh] at he
  · refine ⟨⟨⟨![-g / 2, g / 2, 0, 0]⟩, mem_legPK1Vec_iff.mpr rfl⟩, ?_, ?_⟩
    · simp [twoCellP2NormalTrace, twoCellP2NormalTraceH1, legEvalLeft_4]; ring
    · intro e' he' hne
      fin_cases e'
      · exact absurd rfl hne
      · change legEvalRight ⟨![-g / 2, g / 2, 0, 0]⟩ = 0
        rw [legEvalRight_4]; change (-g / 2) + g / 2 + 0 + 0 = 0; ring
      · exfalso; simp [twoCellIntervalMesh] at he'
  · refine ⟨⟨⟨![g / 2, g / 2, 0, 0]⟩, mem_legPK1Vec_iff.mpr rfl⟩, ?_, ?_⟩
    · simp [twoCellP2NormalTrace, twoCellP2NormalTraceH1, legEvalRight_4]
    · intro e' he' hne
      fin_cases e'
      · change -legEvalLeft ⟨![g / 2, g / 2, 0, 0]⟩ = 0
        rw [legEvalLeft_4]; change -(g / 2 - g / 2 + 0 - 0) = 0; ring
      · exact absurd rfl hne
      · exfalso; simp [twoCellIntervalMesh] at he'
  · refine ⟨⟨⟨![-g / 2, g / 2, 0, 0]⟩, mem_legPK1Vec_iff.mpr rfl⟩, ?_, ?_⟩
    · simp [twoCellP2NormalTrace, twoCellP2NormalTraceH1, legEvalLeft_4]; ring
    · intro e' he' hne
      fin_cases e'
      · exfalso; simp [twoCellIntervalMesh] at he'
      · exact absurd rfl hne
      · change legEvalRight ⟨![-g / 2, g / 2, 0, 0]⟩ = 0
        rw [legEvalRight_4]; change (-g / 2) + g / 2 + 0 + 0 = 0; ring
  · refine ⟨⟨⟨![g / 2, g / 2, 0, 0]⟩, mem_legPK1Vec_iff.mpr rfl⟩, ?_, ?_⟩
    · simp [twoCellP2NormalTrace, twoCellP2NormalTraceH1, legEvalRight_4]
    · intro e' he' hne
      fin_cases e'
      · exfalso; simp [twoCellIntervalMesh] at he'
      · change -legEvalLeft ⟨![g / 2, g / 2, 0, 0]⟩ = 0
        rw [legEvalLeft_4]; change -(g / 2 - g / 2 + 0 - 0) = 0; ring
      · exact absurd rfl hne

private lemma twoCellP1_gradConst (T : Fin 2) (p : legPKCell T)
    (hp : twoCellP1GradOp T p = 0) :
    ∃ c : ℝ, (p : WeightedLegendreVec 5) = c • ⟨![1, 0, 0, 0, 0]⟩ := by
  rcases mem_legPKCell_iff.mp p.2 with ⟨hp2, hp3, hp4⟩
  have hp1 : p.1.coeff 1 = 0 := by
    have h0 := congrArg (fun z : WeightedLegendreVec 4 ↦ z.coeff 0) hp
    simp [twoCellP1GradOp, legDeriv5To4, hp3] at h0
    linarith
  refine ⟨p.1.coeff 0, ?_⟩
  ext i
  fin_cases i <;> simp [hp1, hp2, hp3, hp4]

private lemma twoCellP1_traceConst (T : Fin 2) (e : Fin 3) (p : legPKCell T) (c : ℝ)
    (he : e ∈ twoCellIntervalMesh.cellFaces T)
    (hp : (p : WeightedLegendreVec 5) = c • ⟨![1, 0, 0, 0, 0]⟩) :
    twoCellP1ScalarTrace T e p = c • (1 : ℝ) := by
  have hc : ∀ i : Fin 5, p.1.coeff i = if i = 0 then c else 0 := fun i ↦ by
    have hi := congrArg (fun z : WeightedLegendreVec 5 ↦ z.coeff i) hp
    fin_cases i <;> simpa using hi
  fin_cases T <;> fin_cases e <;> simp [twoCellIntervalMesh] at he <;>
    simp [twoCellP1ScalarTrace, legEvalLeft_5, legEvalRight_5, hc]

/-- Source right-hand side `f = -u''` for `u(x) = 16 x^2 (1 - x)^2` in Legendre coordinates. -/
def twoCellP4Rhs (T : Fin 2) : WeightedLegendreVec 5 :=
  if T = 0 then ⟨![0, 24, -8, 0, 0]⟩ else ⟨![0, -24, -8, 0, 0]⟩

/-- Unique solvability instantiation (`lemma_2_2_existsUnique_isWGSolution`) on the
Legendre `P_1(T)` / `P_2(T)` two-cell WG space for `f = twoCellP4Rhs`. -/
theorem twoCellP1_existsUnique_solution :
    ∃! u_h : WGSpace twoCellIntervalMesh legPKCell (fun _ : Fin 3 ↦ (⊤ : Submodule ℝ ℝ)),
      IsWGSolution twoCellIntervalMesh twoCellP2DivOp twoCellP2NormalTrace twoCellP4Rhs u_h :=
  lemma_2_2_existsUnique_isWGSolution twoCellIntervalMesh
    twoCellP1GradOp twoCellP2DivOp twoCellP1ScalarTrace twoCellP2NormalTrace
    twoCellP1_hasWeakGradGradientBound twoCellP1_ibp (fun _ _ _ _ ↦ trivial)
    twoCellP1_normalLift (fun _ ↦ ⟨![1, 0, 0, 0, 0]⟩) (fun _ ↦ 1) (fun _ ↦ one_ne_zero)
    twoCellP1_gradConst twoCellP1_traceConst
    (fun T ↦ by
      fin_cases T
      · exact ⟨0, 0, CellFaceWalk.refl 0, by decide, by decide⟩
      · exact ⟨1, 2, CellFaceWalk.refl 1, by decide, by decide⟩)
    (fun e heb ↦ by
      fin_cases e
      · exfalso; exact heb (by decide)
      · exact ⟨0, by decide⟩
      · exfalso; exact heb (by decide))
    twoCellP4Rhs

/-- Explicit nonzero discrete WG solution `u_h ≠ 0` solving `IsWGSolution ... twoCellP4Rhs`. -/
def twoCellP1DiscreteSol :
    WGSpace twoCellIntervalMesh legPKCell (fun _ : Fin 3 ↦ (⊤ : Submodule ℝ ℝ)) :=
  (fun T : Fin 2 ↦
    ⟨if T = 0 then ⟨![1 / 2, 3 / 5, 0, 0, 0]⟩ else ⟨![1 / 2, -3 / 5, 0, 0, 0]⟩,
     by fin_cases T <;> exact mem_legPKCell_iff.mpr ⟨rfl, rfl, rfl⟩⟩,
   ⟨fun e : Fin 3 ↦ if e = 1 then ⟨1, trivial⟩ else 0,
    mem_wgBoundarySubmodule_iff.mpr fun e he ↦ by
      fin_cases e <;>
        simp [twoCellIntervalMesh, HybridHighOrder.PolytopalMesh.boundaryFaces_def] at he ⊢⟩)

/-- Exact primal quartic solution `u(x) = 16 x^2 (1 - x)^2` in Legendre `P_4(T)` modes. -/
def twoCellP4ExactCell (T : Fin 2) : WeightedLegendreVec 5 :=
  if T = 0 then ⟨![8 / 15, 3 / 5, -1 / 21, -1 / 10, 1 / 70]⟩
  else ⟨![8 / 15, -3 / 5, -1 / 21, 1 / 10, 1 / 70]⟩

private def twoCellUFace (e : Fin 3) : ℝ := if e = 1 then 1 else 0

private def twoCellWCell (T : Fin 2) : WeightedLegendreVec 5 :=
  if T = 0 then ⟨![1 / 360, 1 / 480, -1 / 1440, 0, 0]⟩
  else ⟨![1 / 360, -1 / 480, -1 / 1440, 0, 0]⟩

private def twoCellWFace (e : Fin 3) : ℝ := if e = 1 then 1 / 240 else 0

private lemma twoCellUFace_bdry : ∀ e ∈ twoCellIntervalMesh.boundaryFaces,
    (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (twoCellUFace e) = 0 := fun e he ↦ by
  fin_cases e <;>
    simp [twoCellIntervalMesh, HybridHighOrder.PolytopalMesh.boundaryFaces_def,
      twoCellUFace] at he ⊢

private lemma twoCellWFace_bdry : ∀ e ∈ twoCellIntervalMesh.boundaryFaces,
    (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (twoCellWFace e) = 0 := fun e he ↦ by
  fin_cases e <;>
    simp [twoCellIntervalMesh, HybridHighOrder.PolytopalMesh.boundaryFaces_def,
      twoCellWFace] at he ⊢

private def twoCellQhU :=
  wgProj twoCellIntervalMesh legPKCell (fun _ : Fin 3 ↦ (⊤ : Submodule ℝ ℝ))
    legProjCell legProjCell_isLocalL2Proj (fun _ ↦ LinearMap.id) legProjFace_isLocalL2Proj
    twoCellP4ExactCell twoCellUFace twoCellUFace_bdry

private def twoCellQhW :=
  wgProj twoCellIntervalMesh legPKCell (fun _ : Fin 3 ↦ (⊤ : Submodule ℝ ℝ))
    legProjCell legProjCell_isLocalL2Proj (fun _ ↦ LinearMap.id) legProjFace_isLocalL2Proj
    twoCellWCell twoCellWFace twoCellWFace_bdry

private lemma twoCellQhU_coord0 :
    (twoCellQhU.1 0 : WeightedLegendreVec 5) = ⟨![8 / 15, 3 / 5, 0, 0, 0]⟩ := by
  dsimp only [twoCellQhU]
  rw [wgProj_fst_apply]
  ext i; fin_cases i <;> simp [legProjCell, twoCellP4ExactCell]

private lemma twoCellQhU_coord1 :
    (twoCellQhU.1 1 : WeightedLegendreVec 5) = ⟨![8 / 15, -3 / 5, 0, 0, 0]⟩ := by
  dsimp only [twoCellQhU]
  rw [wgProj_fst_apply]
  ext i; fin_cases i <;> simp [legProjCell, twoCellP4ExactCell]

private lemma twoCellQhW_coord0 :
    (twoCellQhW.1 0 : WeightedLegendreVec 5) = ⟨![1 / 360, 1 / 480, 0, 0, 0]⟩ := by
  dsimp only [twoCellQhW]
  rw [wgProj_fst_apply]
  ext i; fin_cases i <;> simp [legProjCell, twoCellWCell]

private lemma twoCellQhW_coord1 :
    (twoCellQhW.1 1 : WeightedLegendreVec 5) = ⟨![1 / 360, -1 / 480, 0, 0, 0]⟩ := by
  dsimp only [twoCellQhW]
  rw [wgProj_fst_apply]
  ext i; fin_cases i <;> simp [legProjCell, twoCellWCell]

private lemma brokenNorm_le_of_sq_le {n : ℕ} (g : Fin 2 → WeightedLegendreVec n)
    {B : ℝ} (hB : 0 ≤ B)
    (hsq : ⟪g 0, g 0⟫_ℝ + ⟪g 1, g 1⟫_ℝ ≤ B ^ 2) :
    FiniteElement.brokenNorm g ≤ B := by
  rw [FiniteElement.brokenNorm_def, FiniteElement.brokenNormSq_def, Fin.sum_univ_two,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  exact (Real.sqrt_le_sqrt hsq).trans (le_of_eq (Real.sqrt_sq hB))

private lemma twoCell_isWGSol :
    IsWGSolution twoCellIntervalMesh twoCellP2DivOp twoCellP2NormalTrace
      twoCellP4Rhs twoCellP1DiscreteSol := by
  rw [isWGSolution_iff]
  intro v
  obtain ⟨hgu0, hgu1⟩ := twoCellP1_localWeakGrad_coords twoCellP1DiscreteSol
  obtain ⟨hgv0, hgv1⟩ := twoCellP1_localWeakGrad_coords v
  have hv0_0 : (v.1 0).1.coeff 2 = 0 := (v.1 0).2.1
  have hv0_1 : (v.1 0).1.coeff 3 = 0 := (v.1 0).2.2.1
  have hv0_2 : (v.1 0).1.coeff 4 = 0 := (v.1 0).2.2.2
  have hv1_0 : (v.1 1).1.coeff 2 = 0 := (v.1 1).2.1
  have hv1_1 : (v.1 1).1.coeff 3 = 0 := (v.1 1).2.2.1
  have hv1_2 : (v.1 1).1.coeff 4 = 0 := (v.1 1).2.2.2
  rw [wgBilinForm_def, wgRhs_def, FiniteElement.brokenInner_def, FiniteElement.brokenInner_def,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [weakGradLM_apply, hgu0, hgu1, hgv0, hgv1]
  rw [inner_leg4, inner_leg4, inner_leg5, inner_leg5]
  simp only [twoCellP1DiscreteSol, twoCellP4Rhs, hv0_0, hv0_1, hv0_2, hv1_0, hv1_1, hv1_2,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, ↓reduceIte, one_ne_zero]
  norm_num; ring

private lemma twoCell_greenU (T : Fin 2) (q : legPK1Vec T) :
    ⟪legDeriv5To4 (twoCellP4ExactCell T), (q : WeightedLegendreVec 4)⟫_ℝ +
      ⟪twoCellP4ExactCell T, twoCellP2DivOp T q⟫_ℝ =
      ∑ e ∈ twoCellIntervalMesh.cellFaces T,
        ⟪twoCellUFace e, twoCellP2NormalTrace T e q⟫_ℝ := by
  have hT : T = 0 ∨ T = 1 :=
    match T with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
  rcases hT with rfl | rfl
  · have h := leg_ibp (twoCellP4ExactCell 0) q.1
    have hl : legEvalLeft (twoCellP4ExactCell 0) = 0 := by
      rw [legEvalLeft_5]; simp only [twoCellP4ExactCell]; norm_num
    have hr : legEvalRight (twoCellP4ExactCell 0) = 1 := by
      rw [legEvalRight_5]; simp only [twoCellP4ExactCell]; norm_num
    rw [hl, hr] at h
    have hf0 : twoCellIntervalMesh.cellFaces 0 = {0, 1} := rfl
    have ht0 : twoCellP2NormalTrace 0 0 q = -legEvalLeft q.1 := rfl
    have ht1 : twoCellP2NormalTrace 0 1 q = legEvalRight q.1 := rfl
    have hu0 : twoCellUFace 0 = 0 := rfl
    have hu1 : twoCellUFace 1 = 1 := rfl
    have hd : twoCellP2DivOp 0 q = legDeriv4To5 q.1 := rfl
    rw [hf0, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), ht0, ht1, hu0, hu1, hd]
    simp only [RCLike.inner_apply, conj_trivial] at h ⊢
    linarith [h]
  · have h := leg_ibp (twoCellP4ExactCell 1) q.1
    have hl : legEvalLeft (twoCellP4ExactCell 1) = 1 := by
      rw [legEvalLeft_5]; simp only [twoCellP4ExactCell]; norm_num
    have hr : legEvalRight (twoCellP4ExactCell 1) = 0 := by
      rw [legEvalRight_5]; simp only [twoCellP4ExactCell]; norm_num
    rw [hl, hr] at h
    have hf1 : twoCellIntervalMesh.cellFaces 1 = {1, 2} := rfl
    have ht1 : twoCellP2NormalTrace 1 1 q = -legEvalLeft q.1 := rfl
    have ht2 : twoCellP2NormalTrace 1 2 q = legEvalRight q.1 := rfl
    have hu1 : twoCellUFace 1 = 1 := rfl
    have hu2 : twoCellUFace 2 = 0 := rfl
    have hd : twoCellP2DivOp 1 q = legDeriv4To5 q.1 := rfl
    rw [hf1, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), ht1, ht2, hu1, hu2, hd]
    simp only [RCLike.inner_apply, conj_trivial] at h ⊢
    linarith [h]

private lemma twoCell_greenW (T : Fin 2) (q : legPK1Vec T) :
    ⟪legDeriv5To4 (twoCellWCell T), (q : WeightedLegendreVec 4)⟫_ℝ +
      ⟪twoCellWCell T, twoCellP2DivOp T q⟫_ℝ =
      ∑ e ∈ twoCellIntervalMesh.cellFaces T,
        ⟪twoCellWFace e, twoCellP2NormalTrace T e q⟫_ℝ := by
  have hT : T = 0 ∨ T = 1 :=
    match T with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
  rcases hT with rfl | rfl
  · have h := leg_ibp (twoCellWCell 0) q.1
    have hl : legEvalLeft (twoCellWCell 0) = 0 := by
      rw [legEvalLeft_5]; simp only [twoCellWCell]; norm_num
    have hr : legEvalRight (twoCellWCell 0) = 1 / 240 := by
      rw [legEvalRight_5]; simp only [twoCellWCell]; norm_num
    rw [hl, hr] at h
    have hf0 : twoCellIntervalMesh.cellFaces 0 = {0, 1} := rfl
    have ht0 : twoCellP2NormalTrace 0 0 q = -legEvalLeft q.1 := rfl
    have ht1 : twoCellP2NormalTrace 0 1 q = legEvalRight q.1 := rfl
    have hw0 : twoCellWFace 0 = 0 := rfl
    have hw1 : twoCellWFace 1 = 1 / 240 := rfl
    have hd : twoCellP2DivOp 0 q = legDeriv4To5 q.1 := rfl
    rw [hf0, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), ht0, ht1, hw0, hw1, hd]
    simp only [RCLike.inner_apply, conj_trivial] at h ⊢
    linarith [h]
  · have h := leg_ibp (twoCellWCell 1) q.1
    have hl : legEvalLeft (twoCellWCell 1) = 1 / 240 := by
      rw [legEvalLeft_5]; simp only [twoCellWCell]; norm_num
    have hr : legEvalRight (twoCellWCell 1) = 0 := by
      rw [legEvalRight_5]; simp only [twoCellWCell]; norm_num
    rw [hl, hr] at h
    have hf1 : twoCellIntervalMesh.cellFaces 1 = {1, 2} := rfl
    have ht1 : twoCellP2NormalTrace 1 1 q = -legEvalLeft q.1 := rfl
    have ht2 : twoCellP2NormalTrace 1 2 q = legEvalRight q.1 := rfl
    have hw1 : twoCellWFace 1 = 1 / 240 := rfl
    have hw2 : twoCellWFace 2 = 0 := rfl
    have hd : twoCellP2DivOp 1 q = legDeriv4To5 q.1 := rfl
    rw [hf1, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), ht1, ht2, hw1, hw2, hd]
    simp only [RCLike.inner_apply, conj_trivial] at h ⊢
    linarith [h]

private lemma twoCell_pdeIBP
    {r : Fin 2 → WeightedLegendreVec 5} {sol : Fin 2 → WeightedLegendreVec 5}
    (hr0 : r 0 = -legDeriv4To5 (legDeriv5To4 (sol 0)))
    (hr1 : r 1 = -legDeriv4To5 (legDeriv5To4 (sol 1)))
    (v : WGSpace twoCellIntervalMesh legPKCell (fun _ : Fin 3 ↦ (⊤ : Submodule ℝ ℝ))) :
    wgRhs twoCellIntervalMesh legPKCell (fun _ : Fin 3 ↦ (⊤ : Submodule ℝ ℝ)) r v =
      FiniteElement.brokenInner (fun T ↦ legDeriv5To4 (sol T))
          (fun T ↦ twoCellP1GradOp T (v.1 T)) -
        ∑ T : Fin 2, ∑ e ∈ twoCellIntervalMesh.cellFaces T,
          ⟪twoCellP2NormalTraceH1 T e (legDeriv5To4 (sol T)),
            twoCellP1ScalarTrace T e (v.1 T)⟫_ℝ := by
  have hibp0 := leg_ibp (v.1 0).1 (legDeriv5To4 (sol 0))
  have hibp1 := leg_ibp (v.1 1).1 (legDeriv5To4 (sol 1))
  have hf0 : twoCellIntervalMesh.cellFaces 0 = {0, 1} := rfl
  have hf1 : twoCellIntervalMesh.cellFaces 1 = {1, 2} := rfl
  rw [wgRhs_def, FiniteElement.brokenInner_def, FiniteElement.brokenInner_def,
    Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hr0, hr1,
    inner_neg_left, inner_neg_left, hf0, hf1,
    Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1),
    Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
  change -⟪legDeriv4To5 (legDeriv5To4 (sol 0)), (v.1 0).1⟫_ℝ +
      -⟪legDeriv4To5 (legDeriv5To4 (sol 1)), (v.1 1).1⟫_ℝ =
    ⟪legDeriv5To4 (sol 0), legDeriv5To4 (v.1 0).1⟫_ℝ +
      ⟪legDeriv5To4 (sol 1), legDeriv5To4 (v.1 1).1⟫_ℝ -
      ((⟪-legEvalLeft (legDeriv5To4 (sol 0)), legEvalLeft (v.1 0).1⟫_ℝ +
          ⟪legEvalRight (legDeriv5To4 (sol 0)), legEvalRight (v.1 0).1⟫_ℝ) +
        (⟪-legEvalLeft (legDeriv5To4 (sol 1)), legEvalLeft (v.1 1).1⟫_ℝ +
          ⟪legEvalRight (legDeriv5To4 (sol 1)), legEvalRight (v.1 1).1⟫_ℝ))
  have hc0 :
      ⟪legDeriv5To4 (v.1 0).1, legDeriv5To4 (sol 0)⟫_ℝ =
        ⟪legDeriv5To4 (sol 0), legDeriv5To4 (v.1 0).1⟫_ℝ := real_inner_comm _ _
  have hc0' :
      ⟪(v.1 0).1, legDeriv4To5 (legDeriv5To4 (sol 0))⟫_ℝ =
        ⟪legDeriv4To5 (legDeriv5To4 (sol 0)), (v.1 0).1⟫_ℝ := real_inner_comm _ _
  have hc1 :
      ⟪legDeriv5To4 (v.1 1).1, legDeriv5To4 (sol 1)⟫_ℝ =
        ⟪legDeriv5To4 (sol 1), legDeriv5To4 (v.1 1).1⟫_ℝ := real_inner_comm _ _
  have hc1' :
      ⟪(v.1 1).1, legDeriv4To5 (legDeriv5To4 (sol 1))⟫_ℝ =
        ⟪legDeriv4To5 (legDeriv5To4 (sol 1)), (v.1 1).1⟫_ℝ := real_inner_comm _ _
  rw [hc0, hc0'] at hibp0
  rw [hc1, hc1'] at hibp1
  rw [inner_neg_left, inner_neg_left]
  simp only [RCLike.inner_apply, conj_trivial] at hibp0 hibp1 ⊢
  linarith

/-- **Non-vacuity & genuine Theorem 3.1 + Lemma 2.2 instantiation**: directly invokes BOTH
`eq_zero_of_weakGrad_eq_zero` and `theorem_3_1_convergence` on the two-cell Legendre `P_4/P_1`
and `P_3/P_2` WG space for the quartic Poisson problem `-u'' = f` (`u(x) = 16 x^2 (1 - x)^2`),
verifying that `legProjCell 0 ≠ LinearMap.id`, `legProjVec 0 ≠ LinearMap.id`, `u_h ≠ 0`, the
discrete errors are genuinely nonzero, and the Theorem 3.1 bound holds directly by invocation of
`theorem_3_1_convergence`. -/
theorem twoCellWG_nontrivial_solution_and_convergence :
    let uFace : Fin 3 → ℝ := fun e ↦ if e = 1 then 1 else 0
    let gradU : Fin 2 → WeightedLegendreVec 4 := fun T ↦ legDeriv5To4 (twoCellP4ExactCell T)
    let qhU := wgProj twoCellIntervalMesh legPKCell (fun _ : Fin 3 ↦ (⊤ : Submodule ℝ ℝ))
      legProjCell legProjCell_isLocalL2Proj (fun _ ↦ LinearMap.id) legProjFace_isLocalL2Proj
      twoCellP4ExactCell uFace (fun e he ↦ by
        fin_cases e <;>
          simp [twoCellIntervalMesh, HybridHighOrder.PolytopalMesh.boundaryFaces_def,
            uFace] at he ⊢)
    legProjCell 0 ≠ LinearMap.id ∧
      legProjVec 0 ≠ LinearMap.id ∧
      twoCellP1DiscreteSol ≠ 0 ∧
      (∀ u : WGSpace twoCellIntervalMesh legPKCell (fun _ : Fin 3 ↦ (⊤ : Submodule ℝ ℝ)),
        weakGradLM twoCellIntervalMesh twoCellP2DivOp twoCellP2NormalTrace u = 0 → u = 0) ∧
      IsWGSolution twoCellIntervalMesh twoCellP2DivOp twoCellP2NormalTrace twoCellP4Rhs
        twoCellP1DiscreteSol ∧
      (qhU.1 0 : WeightedLegendreVec 5) -
        (twoCellP1DiscreteSol.1 0 : WeightedLegendreVec 5) ≠ 0 ∧
      legProjVec 0 (gradU 0) -
        (weakGradLM twoCellIntervalMesh twoCellP2DivOp twoCellP2NormalTrace
          twoCellP1DiscreteSol 0 : WeightedLegendreVec 4) ≠ 0 ∧
      (1 / 2 : ℝ) *
        FiniteElement.brokenNorm
          (fun T : Fin 2 ↦ legProjVec T (gradU T) -
            (weakGradLM twoCellIntervalMesh twoCellP2DivOp twoCellP2NormalTrace
              twoCellP1DiscreteSol T : WeightedLegendreVec 4)) +
        FiniteElement.brokenNorm
          (fun T : Fin 2 ↦
            (qhU.1 T : WeightedLegendreVec 5) -
              (twoCellP1DiscreteSol.1 T : WeightedLegendreVec 5)) ≤
        ((2 * 3 * (1 / Real.sqrt (1 - 1 / 2) + 1)) +
          ((7 * 1 + (2 * 3) * 1 + 1 * (2 * 3 * (1 / Real.sqrt (1 - 1 / 2) + 1) ^ 2)) * 30)) *
          (1 / 2 : ℝ) ^ (1 + 3) * (1 : ℝ) := by
  dsimp only
  have hProjCell_ne : legProjCell 0 ≠ LinearMap.id := fun h0 ↦ by
    have h1 := congrArg (fun L : WeightedLegendreVec 5 →ₗ[ℝ] WeightedLegendreVec 5 ↦
      (L ⟨![0, 0, 1, 0, 0]⟩).coeff 2) h0
    simp [legProjCell] at h1
  have hProjVec_ne : legProjVec 0 ≠ LinearMap.id := fun h0 ↦ by
    have h1 := congrArg (fun L : WeightedLegendreVec 4 →ₗ[ℝ] WeightedLegendreVec 4 ↦
      (L ⟨![0, 0, 0, 1]⟩).coeff 3) h0
    simp [legProjVec] at h1
  have hu_ne : twoCellP1DiscreteSol ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun v : WGSpace twoCellIntervalMesh legPKCell
        (fun _ : Fin 3 ↦ (⊤ : Submodule ℝ ℝ)) ↦ (v.2.1 1 : ℝ)) h0
    simp [twoCellP1DiscreteSol] at h1
  have hKer :
      ∀ u : WGSpace twoCellIntervalMesh legPKCell (fun _ : Fin 3 ↦ (⊤ : Submodule ℝ ℝ)),
        weakGradLM twoCellIntervalMesh twoCellP2DivOp twoCellP2NormalTrace u = 0 → u = 0 :=
    fun _ hw ↦ eq_zero_of_weakGrad_eq_zero twoCellIntervalMesh twoCellP1GradOp twoCellP2DivOp
      twoCellP1ScalarTrace twoCellP2NormalTrace twoCellP1_hasWeakGradGradientBound twoCellP1_ibp
      (fun _ _ _ _ ↦ trivial) twoCellP1_normalLift (fun _ ↦ ⟨![1, 0, 0, 0, 0]⟩)
      (fun _ ↦ 1) (fun _ ↦ one_ne_zero) twoCellP1_gradConst twoCellP1_traceConst
      (fun T ↦ by
        fin_cases T
        · exact ⟨0, 0, CellFaceWalk.refl 0, by decide, by decide⟩
        · exact ⟨1, 2, CellFaceWalk.refl 1, by decide, by decide⟩)
      (fun e heb ↦ by
        fin_cases e
        · exfalso; exact heb (by decide)
        · exact ⟨0, by decide⟩
        · exfalso; exact heb (by decide)) hw
  have hQhU0_eq :
      (twoCellQhU.1 0 : WeightedLegendreVec 5) = ⟨![8 / 15, 3 / 5, 0, 0, 0]⟩ :=
    twoCellQhU_coord0
  have hQhU1_eq :
      (twoCellQhU.1 1 : WeightedLegendreVec 5) = ⟨![8 / 15, -3 / 5, 0, 0, 0]⟩ :=
    twoCellQhU_coord1
  have hQhW0_eq :
      (twoCellQhW.1 0 : WeightedLegendreVec 5) = ⟨![1 / 360, 1 / 480, 0, 0, 0]⟩ :=
    twoCellQhW_coord0
  have hQhW1_eq :
      (twoCellQhW.1 1 : WeightedLegendreVec 5) = ⟨![1 / 360, -1 / 480, 0, 0, 0]⟩ :=
    twoCellQhW_coord1
  have hCellErr_ne :
      (twoCellQhU.1 0 : WeightedLegendreVec 5) -
        (twoCellP1DiscreteSol.1 0 : WeightedLegendreVec 5) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun z : WeightedLegendreVec 5 ↦ z.coeff 0) h0
    rw [hQhU0_eq] at h1
    simp [twoCellP1DiscreteSol] at h1
    norm_num at h1
  have hGradErr_ne :
      legProjVec 0 (legDeriv5To4 (twoCellP4ExactCell 0)) -
        (weakGradLM twoCellIntervalMesh twoCellP2DivOp twoCellP2NormalTrace
          twoCellP1DiscreteSol 0 : WeightedLegendreVec 4) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun z : WeightedLegendreVec 4 ↦ z.coeff 1) h0
    obtain ⟨hgu0, _⟩ := twoCellP1_localWeakGrad_coords twoCellP1DiscreteSol
    rw [weakGradLM_apply, hgu0] at h1
    simp [twoCellP4ExactCell, legDeriv5To4, legProjVec, twoCellP1DiscreteSol] at h1
    norm_num at h1
  have hFluxZeroU :
      ∀ v : WGSpace twoCellIntervalMesh legPKCell (fun _ : Fin 3 ↦ (⊤ : Submodule ℝ ℝ)),
        ∑ T : Fin 2, ∑ e ∈ twoCellIntervalMesh.cellFaces T,
          ⟪twoCellP2NormalTraceH1 T e (legDeriv5To4 (twoCellP4ExactCell T)),
            (v.2.1 e : ℝ)⟫_ℝ = 0 := fun v ↦ by
    have hr0 : legEvalRight (legDeriv5To4 (twoCellP4ExactCell 0)) = 0 := by
      rw [legEvalRight_4]; simp [twoCellP4ExactCell, legDeriv5To4]; norm_num
    have hl1 : legEvalLeft (legDeriv5To4 (twoCellP4ExactCell 1)) = 0 := by
      rw [legEvalLeft_4]; simp [twoCellP4ExactCell, legDeriv5To4]; norm_num
    have hb0 : (v.2.1 0 : ℝ) = 0 :=
      congrArg Subtype.val ((mem_wgBoundarySubmodule_iff.mp v.2.2) 0 (by decide))
    have hb2 : (v.2.1 2 : ℝ) = 0 :=
      congrArg Subtype.val ((mem_wgBoundarySubmodule_iff.mp v.2.2) 2 (by decide))
    simp [twoCellIntervalMesh, Fin.sum_univ_two, twoCellP2NormalTraceH1,
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1),
      Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), hr0, hl1, hb0, hb2]
  have hFluxZeroW :
      ∀ v : WGSpace twoCellIntervalMesh legPKCell (fun _ : Fin 3 ↦ (⊤ : Submodule ℝ ℝ)),
        ∑ T : Fin 2, ∑ e ∈ twoCellIntervalMesh.cellFaces T,
          ⟪twoCellP2NormalTraceH1 T e (legDeriv5To4 (twoCellWCell T)),
            (v.2.1 e : ℝ)⟫_ℝ = 0 := fun v ↦ by
    have hr0 : legEvalRight (legDeriv5To4 (twoCellWCell 0)) = 0 := by
      rw [legEvalRight_4]; simp [twoCellWCell, legDeriv5To4]; norm_num
    have hl1 : legEvalLeft (legDeriv5To4 (twoCellWCell 1)) = 0 := by
      rw [legEvalLeft_4]; simp [twoCellWCell, legDeriv5To4]; norm_num
    have hb0 : (v.2.1 0 : ℝ) = 0 :=
      congrArg Subtype.val ((mem_wgBoundarySubmodule_iff.mp v.2.2) 0 (by decide))
    have hb2 : (v.2.1 2 : ℝ) = 0 :=
      congrArg Subtype.val ((mem_wgBoundarySubmodule_iff.mp v.2.2) 2 (by decide))
    simp [twoCellIntervalMesh, Fin.sum_univ_two, twoCellP2NormalTraceH1,
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1),
      Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), hr0, hl1, hb0, hb2]
  have hfr0 : twoCellP4Rhs 0 = -legDeriv4To5 (legDeriv5To4 (twoCellP4ExactCell 0)) := by
    dsimp only [twoCellP4Rhs, twoCellP4ExactCell, legDeriv5To4, legDeriv4To5]
    ext i; fin_cases i <;>
      simp only [WeightedLegendreVec.coeff_neg, Pi.neg_apply] <;> norm_num
  have hfr1 : twoCellP4Rhs 1 = -legDeriv4To5 (legDeriv5To4 (twoCellP4ExactCell 1)) := by
    dsimp only [twoCellP4Rhs, twoCellP4ExactCell, legDeriv5To4, legDeriv4To5]
    ext i; fin_cases i <;>
      simp only [WeightedLegendreVec.coeff_neg, Pi.neg_apply] <;> norm_num
  have he0_0 :
      (twoCellQhU.1 0 : WeightedLegendreVec 5) -
        (twoCellP1DiscreteSol.1 0 : WeightedLegendreVec 5) =
      -legDeriv4To5 (legDeriv5To4 (twoCellWCell 0)) := by
    rw [hQhU0_eq]
    dsimp only [twoCellP1DiscreteSol, twoCellWCell, legDeriv5To4, legDeriv4To5]
    ext i; fin_cases i <;>
      simp only [WeightedLegendreVec.coeff_sub, Pi.sub_apply,
        WeightedLegendreVec.coeff_neg, Pi.neg_apply] <;> norm_num
  have he0_1 :
      (twoCellQhU.1 1 : WeightedLegendreVec 5) -
        (twoCellP1DiscreteSol.1 1 : WeightedLegendreVec 5) =
      -legDeriv4To5 (legDeriv5To4 (twoCellWCell 1)) := by
    rw [hQhU1_eq]
    dsimp only [twoCellP1DiscreteSol, twoCellWCell, legDeriv5To4, legDeriv4To5]
    ext i; fin_cases i <;>
      simp only [WeightedLegendreVec.coeff_sub, Pi.sub_apply,
        WeightedLegendreVec.coeff_neg, Pi.neg_apply] <;> norm_num
  have hCellIBP_W : ∀ (T : Fin 2) (q : legPK1Vec T),
      ⟪legDeriv5To4 (twoCellWCell T) - twoCellP1GradOp T (twoCellQhW.1 T),
          (q : WeightedLegendreVec 4)⟫_ℝ +
        ⟪twoCellWCell T - (twoCellQhW.1 T : WeightedLegendreVec 5), twoCellP2DivOp T q⟫_ℝ =
        ∑ e ∈ twoCellIntervalMesh.cellFaces T,
          ⟪twoCellWFace e - twoCellP1ScalarTrace T e (twoCellQhW.1 T),
            twoCellP2NormalTrace T e q⟫_ℝ := by
    intro T q
    have hg_diff : legDeriv5To4 (twoCellWCell T) - twoCellP1GradOp T (twoCellQhW.1 T) =
        legDeriv5To4 (twoCellWCell T - (twoCellQhW.1 T : WeightedLegendreVec 5)) := by
      simp [twoCellP1GradOp, map_sub]
    rw [hg_diff]
    have hT : T = 0 ∨ T = 1 :=
      match T with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
    rcases hT with rfl | rfl
    · have h := leg_ibp (twoCellWCell 0 - (twoCellQhW.1 0 : WeightedLegendreVec 5)) q.1
      have hl : legEvalLeft (twoCellWCell 0) = 0 := by
        rw [legEvalLeft_5]; simp only [twoCellWCell]; norm_num
      have hr : legEvalRight (twoCellWCell 0) = 1 / 240 := by
        rw [legEvalRight_5]; simp only [twoCellWCell]; norm_num
      have hf0 : twoCellIntervalMesh.cellFaces 0 = {0, 1} := rfl
      have ht0 : twoCellP2NormalTrace 0 0 q = -legEvalLeft q.1 := rfl
      have ht1 : twoCellP2NormalTrace 0 1 q = legEvalRight q.1 := rfl
      have hs0 : twoCellP1ScalarTrace 0 0 (twoCellQhW.1 0) =
          legEvalLeft (twoCellQhW.1 0 : WeightedLegendreVec 5) := rfl
      have hs1 : twoCellP1ScalarTrace 0 1 (twoCellQhW.1 0) =
          legEvalRight (twoCellQhW.1 0 : WeightedLegendreVec 5) := rfl
      have hw0 : twoCellWFace 0 = 0 := rfl
      have hw1 : twoCellWFace 1 = 1 / 240 := rfl
      have hd : twoCellP2DivOp 0 q = legDeriv4To5 q.1 := rfl
      rw [hf0, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), ht0, ht1, hs0, hs1, hw0, hw1, hd]
      simp only [map_sub, hl, hr, RCLike.inner_apply, conj_trivial] at h ⊢
      linarith [h]
    · have h := leg_ibp (twoCellWCell 1 - (twoCellQhW.1 1 : WeightedLegendreVec 5)) q.1
      have hl : legEvalLeft (twoCellWCell 1) = 1 / 240 := by
        rw [legEvalLeft_5]; simp only [twoCellWCell]; norm_num
      have hr : legEvalRight (twoCellWCell 1) = 0 := by
        rw [legEvalRight_5]; simp only [twoCellWCell]; norm_num
      have hf1 : twoCellIntervalMesh.cellFaces 1 = {1, 2} := rfl
      have ht1 : twoCellP2NormalTrace 1 1 q = -legEvalLeft q.1 := rfl
      have ht2 : twoCellP2NormalTrace 1 2 q = legEvalRight q.1 := rfl
      have hs1 : twoCellP1ScalarTrace 1 1 (twoCellQhW.1 1) =
          legEvalLeft (twoCellQhW.1 1 : WeightedLegendreVec 5) := rfl
      have hs2 : twoCellP1ScalarTrace 1 2 (twoCellQhW.1 1) =
          legEvalRight (twoCellQhW.1 1 : WeightedLegendreVec 5) := rfl
      have hw1 : twoCellWFace 1 = 1 / 240 := rfl
      have hw2 : twoCellWFace 2 = 0 := rfl
      have hd : twoCellP2DivOp 1 q = legDeriv4To5 q.1 := rfl
      rw [hf1, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), ht1, ht2, hs1, hs2, hw1, hw2, hd]
      simp only [map_sub, hl, hr, RCLike.inner_apply, conj_trivial] at h ⊢
      linarith [h]
  have hDivErr :
      FiniteElement.brokenNorm
        (fun T ↦ twoCellP2DivOp T
          ⟨legProjVec T (legDeriv5To4 (twoCellP4ExactCell T)) -
            legBDMInterp T (legDeriv5To4 (twoCellP4ExactCell T)),
           Submodule.sub_mem (legPK1Vec T)
             ((legProjVec_isLocalL2Proj T).mem_range (legDeriv5To4 (twoCellP4ExactCell T)))
             (legBDM_isInterpolant.mem_range T (legDeriv5To4 (twoCellP4ExactCell T)))⟩) ≤
        (7 : ℝ) * (1 / 2 : ℝ) ^ (1 + 1) * 1 := by
    refine brokenNorm_le_of_sq_le _ (by norm_num) ?_
    rw [inner_leg5, inner_leg5]
    simp [twoCellP2DivOp, legProjVec, legBDMInterp, twoCellP4ExactCell, legDeriv5To4,
      legDeriv4To5]
    norm_num
  have hWErr :
      FiniteElement.brokenNorm
        (fun T ↦ twoCellWCell T - (twoCellQhW.1 T : WeightedLegendreVec 5)) ≤
        (1 : ℝ) * (1 / 2 : ℝ) ^ 2 * 1 := by
    refine brokenNorm_le_of_sq_le _ (by norm_num) ?_
    rw [inner_leg5, inner_leg5, hQhW0_eq, hQhW1_eq]
    simp [twoCellWCell]
    norm_num
  have hApproxL2_U :
      FiniteElement.brokenNorm
        (fun T ↦ legProjVec T (legDeriv5To4 (twoCellP4ExactCell T)) -
          legDeriv5To4 (twoCellP4ExactCell T)) ≤
        (3 : ℝ) * (1 / 2 : ℝ) ^ (1 + 2) * 1 := by
    refine brokenNorm_le_of_sq_le _ (by norm_num) ?_
    rw [inner_leg4, inner_leg4]
    simp [legProjVec, twoCellP4ExactCell, legDeriv5To4]
    norm_num
  have hApproxBDM_U :
      FiniteElement.brokenNorm
        (fun T ↦ legDeriv5To4 (twoCellP4ExactCell T) -
          legBDMInterp T (legDeriv5To4 (twoCellP4ExactCell T))) ≤
        (3 : ℝ) * (1 / 2 : ℝ) ^ (1 + 2) * 1 := by
    refine brokenNorm_le_of_sq_le _ (by norm_num) ?_
    rw [inner_leg4, inner_leg4]
    simp [legBDMInterp, twoCellP4ExactCell, legDeriv5To4]
    norm_num
  have hWGradErr :
      FiniteElement.brokenNorm
        (fun T ↦ legDeriv5To4 (twoCellWCell T) - twoCellP1GradOp T (twoCellQhW.1 T)) ≤
        (1 : ℝ) * (1 / 2 : ℝ) * 1 := by
    refine brokenNorm_le_of_sq_le _ (by norm_num) ?_
    simp only [twoCellP1GradOp, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype]
    rw [inner_leg4, inner_leg4, hQhW0_eq, hQhW1_eq]
    simp [twoCellWCell, legDeriv5To4]
    norm_num
  have hVecErrW :
      FiniteElement.brokenNorm
        (fun T ↦ legProjVec T (legDeriv5To4 (twoCellWCell T)) -
          legBDMInterp T (legDeriv5To4 (twoCellWCell T))) ≤
        (1 : ℝ) * (1 / 2 : ℝ) * 1 := by
    refine brokenNorm_le_of_sq_le _ (by norm_num) ?_
    rw [inner_leg4, inner_leg4]
    simp [legProjVec, legBDMInterp, twoCellWCell, legDeriv5To4]
  have hReg : (1 : ℝ) ≤
      (30 : ℝ) *
        FiniteElement.brokenNorm
          (fun T ↦ (twoCellQhU.1 T : WeightedLegendreVec 5) -
            (twoCellP1DiscreteSol.1 T : WeightedLegendreVec 5)) := by
    have hsq :
        ⟪(twoCellQhU.1 0 : WeightedLegendreVec 5) -
            (twoCellP1DiscreteSol.1 0 : WeightedLegendreVec 5),
            (twoCellQhU.1 0 : WeightedLegendreVec 5) -
              (twoCellP1DiscreteSol.1 0 : WeightedLegendreVec 5)⟫_ℝ +
          ⟪(twoCellQhU.1 1 : WeightedLegendreVec 5) -
            (twoCellP1DiscreteSol.1 1 : WeightedLegendreVec 5),
            (twoCellQhU.1 1 : WeightedLegendreVec 5) -
              (twoCellP1DiscreteSol.1 1 : WeightedLegendreVec 5)⟫_ℝ =
          (1 / 30 : ℝ) ^ 2 := by
      rw [inner_leg5, inner_leg5, hQhU0_eq, hQhU1_eq]
      simp [twoCellP1DiscreteSol]
      norm_num
    have hbn :
        FiniteElement.brokenNorm
          (fun T ↦ (twoCellQhU.1 T : WeightedLegendreVec 5) -
            (twoCellP1DiscreteSol.1 T : WeightedLegendreVec 5)) = 1 / 30 := by
      rw [FiniteElement.brokenNorm_def, FiniteElement.brokenNormSq_def, Fin.sum_univ_two,
        ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hsq]
      exact Real.sqrt_sq (by norm_num)
    rw [hbn]; norm_num
  have hConv := theorem_3_1_convergence (k := 1)
    (projCell := legProjCell) (hProjCell := legProjCell_isLocalL2Proj)
    (projFace := fun _ ↦ LinearMap.id) (hProjFace := legProjFace_isLocalL2Proj)
    (projVec := legProjVec) (hProjVec := legProjVec_isLocalL2Proj)
    legBDM_isInterpolant
    (fun T q ↦ mem_legPKCell_iff.mpr <| by
      have hq := mem_legPK1Vec_iff.mp q.2
      simp [twoCellP2DivOp, legDeriv4To5, hq])
    (fun _ _ _ _ ↦ trivial)
    (fun T p ↦ mem_legPK1Vec_iff.mpr <| by
      have hp := mem_legPKCell_iff.mp p.2
      simp [twoCellP1GradOp, legDeriv5To4, hp.2.2])
    (fun _ _ _ _ ↦ trivial)
    twoCellP1_ibp
    (by norm_num) twoCellP1_hasLocalWeakGradControl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    twoCellP4Rhs twoCellP4ExactCell twoCellUFace (fun T ↦ legDeriv5To4 (twoCellP4ExactCell T))
    twoCellUFace_bdry twoCell_greenU hFluxZeroU (twoCell_pdeIBP hfr0 hfr1) twoCell_isWGSol
    twoCellWCell twoCellWFace (fun T ↦ legDeriv5To4 (twoCellWCell T))
    twoCellWFace_bdry twoCell_greenW hFluxZeroW (twoCell_pdeIBP he0_0 he0_1) hCellIBP_W
    hDivErr hWErr hApproxL2_U hApproxBDM_U hWGradErr hVecErrW hReg
  exact ⟨hProjCell_ne, hProjVec_ne, hu_ne, hKer, twoCell_isWGSol, hCellErr_ne, hGradErr_ne,
    hConv⟩

end Papers.arxiv_2407_19382

