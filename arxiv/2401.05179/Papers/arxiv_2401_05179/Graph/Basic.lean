module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Florentin Münch, Melchior Wirth, Haonan Zhang, "Intertwining Curvature Bounds for Graphs and
Quantum Markov Semigroups", arXiv:2401.05179 (v1), https://arxiv.org/abs/2401.05179v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Combinatorics.SimpleGraph.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Weighted Graph Hilbert Spaces, Laplacian, Heat Semigroup, and Carré du Champ

Foundational graph calculus on finite weighted graphs `(X, b, m)`:
`VertexL2` (`ℓ²(X, m)`), `EdgeL2` (`ℓ²(X × X, b/2)` on `EdgeSupport`), graph Laplacian `L`,
discrete gradient `∂`, factorization `L = ∂* ∘ ∂`, heat semigroup `P_t = exp(-t L)` with
self-adjointness and positivity preservation, and carré du champ operators `Γ` and `Γ₂`.

## Main declarations

* `FiniteWeightedGraph`, `FiniteWeightedGraph.IsAdj`, `FiniteWeightedGraph.toSimpleGraph`
* `vertexInner`, `edgeInner`, `VertexL2`, `EdgeSupport`, `EdgeL2`
* `FiniteWeightedGraph.laplacian`, `FiniteWeightedGraph.laplacianReal`, `FiniteWeightedGraph.grad`,
  `FiniteWeightedGraph.laplacian_eq_grad_adjoint_comp_grad`, `FiniteWeightedGraph.heatSemigroup`,
  `FiniteWeightedGraph.heatSemigroupReal`, `FiniteWeightedGraph.heatSemigroupReal_nonneg`,
  `FiniteWeightedGraph.heatSemigroupReal_pos`
* `tensorFun`, `FiniteWeightedGraph.edgeMul`, `FiniteWeightedGraph.carreDuChamp`,
  `FiniteWeightedGraph.carreDuChamp_eq`, `FiniteWeightedGraph.carreDuChampDiag`,
  `FiniteWeightedGraph.carreDuChamp₂`

## Source correspondence

* `Draft_2024_01_09_f.tex` (arXiv:2401.05179v1, Section
  `\label{sec:graphs}`, lines 220–292).

## Formalization notes

None.
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2401_05179

namespace WeightedGraphCurvature

/-! ### Finite weighted graphs -/

/-- A finite weighted graph `(X, b, m)` with symmetric nonnegative edge weight `b` vanishing on the
diagonal and strictly positive vertex measure `m`. -/
@[ext]
structure FiniteWeightedGraph (X : Type*) [Fintype X] where
  /-- Edge weight function `b(x, y) ≥ 0`. -/
  b : X → X → ℝ
  /-- Vertex weight function `m(x) > 0`. -/
  m : X → ℝ
  /-- Edge weights are nonnegative. -/
  b_nonneg : ∀ x y, 0 ≤ b x y
  /-- Edge weights are symmetric: `b(x, y) = b(y, x)`. -/
  b_symm : ∀ x y, b x y = b y x
  /-- Edge weights vanish on the diagonal: `b(x, x) = 0`. -/
  b_diag : ∀ x, b x x = 0
  /-- Vertex weights are strictly positive. -/
  m_pos : ∀ x, 0 < m x

section GraphBasics

variable {X : Type*} [Fintype X]

namespace FiniteWeightedGraph
theorem m_nonneg (G : FiniteWeightedGraph X) (x : X) : 0 ≤ G.m x := (G.m_pos x).le
theorem m_ne_zero (G : FiniteWeightedGraph X) (x : X) : G.m x ≠ 0 := (G.m_pos x).ne'
theorem b_eq_zero_of_not_pos (G : FiniteWeightedGraph X) {x y : X} (h : ¬ 0 < G.b x y) :
    G.b x y = 0 := le_antisymm (not_lt.mp h) (G.b_nonneg x y)
/-- Adjacency predicate: `x` and `y` are adjacent iff `0 < b(x, y)`. -/
def IsAdj (G : FiniteWeightedGraph X) (x y : X) : Prop := 0 < G.b x y
theorem isAdj_def (G : FiniteWeightedGraph X) (x y : X) : G.IsAdj x y = (0 < G.b x y) := rfl
@[simp, grind =] theorem isAdj_iff (G : FiniteWeightedGraph X) (x y : X) :
    G.IsAdj x y ↔ 0 < G.b x y := Iff.rfl
theorem isAdj_symm {G : FiniteWeightedGraph X} {x y : X} (h : G.IsAdj x y) : G.IsAdj y x := by
  rwa [isAdj_iff, G.b_symm]
theorem isAdj_irrefl (G : FiniteWeightedGraph X) (x : X) : ¬ G.IsAdj x x := by
  simp [isAdj_iff, G.b_diag x]
/-- The simple undirected graph on `X` induced by `{ {x, y} | b(x, y) > 0 }`. -/
def toSimpleGraph (G : FiniteWeightedGraph X) : SimpleGraph X where
  Adj := G.IsAdj; symm := ⟨fun _ _ h ↦ G.isAdj_symm h⟩; loopless := ⟨fun x h ↦ G.isAdj_irrefl x h⟩
@[simp, grind =] theorem toSimpleGraph_adj (G : FiniteWeightedGraph X) (x y : X) :
    G.toSimpleGraph.Adj x y ↔ G.IsAdj x y := Iff.rfl
end FiniteWeightedGraph

/-! ### Weighted vertex and edge Hilbert spaces -/

/-- Weighted vertex inner product `⟨f, g⟩_m = ∑ x, conj(f x) * g x * m(x)`. -/
noncomputable def vertexInner (G : FiniteWeightedGraph X) (f g : X → ℂ) : ℂ :=
  ∑ x : X, star (f x) * g x * (G.m x : ℂ)
theorem vertexInner_def (G : FiniteWeightedGraph X) (f g : X → ℂ) :
    vertexInner G f g = ∑ x : X, star (f x) * g x * (G.m x : ℂ) := rfl
/-- Weighted edge inner product `⟨ξ, η⟩_{b/2} = (1 / 2) ∑ x y, conj(ξ(x, y)) * η(x, y) * b(x, y)`.
-/
noncomputable def edgeInner (G : FiniteWeightedGraph X) (ξ η : X × X → ℂ) : ℂ :=
  (1 / 2 : ℂ) * ∑ x : X, ∑ y : X, star (ξ (x, y)) * η (x, y) * (G.b x y : ℂ)
theorem edgeInner_def (G : FiniteWeightedGraph X) (ξ η : X × X → ℂ) :
    edgeInner G ξ η =
      (1 / 2 : ℂ) * ∑ x : X, ∑ y : X, star (ξ (x, y)) * η (x, y) * (G.b x y : ℂ) := rfl
/-- The complex vertex Hilbert space `ℓ²(X, m)` on a finite weighted graph `G`. -/
structure VertexL2 (G : FiniteWeightedGraph X) where
  /-- The underlying vertex function `X → ℂ`. -/ toFun : X → ℂ
/-- The support `{ (x, y) ∈ X × X | b(x, y) > 0 }` of edge weights of `G`. -/
abbrev EdgeSupport (G : FiniteWeightedGraph X) : Type _ := {e : X × X // 0 < G.b e.1 e.2}
/-- The complex edge Hilbert space `ℓ²(X × X, b/2)` represented on `{ b(x, y) > 0 }`. -/
structure EdgeL2 (G : FiniteWeightedGraph X) where
  /-- The underlying function on positively weighted directed edges. -/ toFun : EdgeSupport G → ℂ

namespace VertexL2

instance (G : FiniteWeightedGraph X) : FunLike (VertexL2 G) X ℂ where
  coe := VertexL2.toFun; coe_injective := by rintro ⟨_⟩ ⟨_⟩ rfl; rfl
@[ext] theorem ext {G : FiniteWeightedGraph X} {f g : VertexL2 G} (h : ∀ x, f x = g x) :
    f = g := DFunLike.ext f g h
@[simp] theorem coe_mk (G : FiniteWeightedGraph X) (f : X → ℂ) (x : X) :
    (⟨f⟩ : VertexL2 G) x = f x := rfl

/-- Construct a `VertexL2 G` element from `X → ℂ`. -/
def ofFun (G : FiniteWeightedGraph X) (f : X → ℂ) : VertexL2 G := ⟨f⟩
@[simp, grind =] theorem ofFun_apply (G : FiniteWeightedGraph X) (f : X → ℂ) (x : X) :
    ofFun G f x = f x := rfl
@[simp] theorem ofFun_coe (G : FiniteWeightedGraph X) (f : VertexL2 G) : ofFun G f = f := rfl

/-- Construct a `VertexL2 G` element from `X → ℝ`. -/
def ofReal (G : FiniteWeightedGraph X) (f : X → ℝ) : VertexL2 G := ⟨fun x ↦ (f x : ℂ)⟩
@[simp, grind =] theorem ofReal_apply (G : FiniteWeightedGraph X) (f : X → ℝ) (x : X) :
    ofReal G f x = (f x : ℂ) := rfl

/-- Standard indicator basis vector at vertex `x`. -/
noncomputable def basis (G : FiniteWeightedGraph X) (x : X) : VertexL2 G :=
  ⟨fun y ↦ by classical exact if y = x then 1 else 0⟩
@[simp] theorem basis_apply_self (G : FiniteWeightedGraph X) (x : X) : basis G x x = 1 := by
  classical change (if x = x then (1 : ℂ) else 0) = 1; simp
@[simp] theorem basis_apply_ne (G : FiniteWeightedGraph X) {x y : X} (h : y ≠ x) :
    basis G x y = 0 := by classical change (if y = x then (1 : ℂ) else 0) = 0; simp [h]
@[simp, grind =] theorem basis_apply [DecidableEq X] (G : FiniteWeightedGraph X) (x y : X) :
    basis G x y = if y = x then 1 else 0 := by by_cases h : y = x <;> simp [h]

/-- Constant-one function in `VertexL2 G`. -/
def ones (G : FiniteWeightedGraph X) : VertexL2 G := ⟨fun _ ↦ 1⟩
@[simp, grind =] theorem ones_apply (G : FiniteWeightedGraph X) (x : X) : ones G x = 1 := rfl
instance (G : FiniteWeightedGraph X) : Star (VertexL2 G) where star f := ⟨fun x ↦ star (f x)⟩
@[simp, grind =] theorem star_apply (G : FiniteWeightedGraph X) (f : VertexL2 G) (x : X) :
    (star f) x = star (f x) := rfl

/-- Canonical unitary embedding of `VertexL2 G` into `EuclideanSpace ℂ X`. -/
noncomputable def toEuclidean (G : FiniteWeightedGraph X) (f : VertexL2 G) : EuclideanSpace ℂ X :=
  WithLp.toLp 2 (fun x ↦ (Real.sqrt (G.m x) : ℂ) * f x)

theorem toEuclidean_injective (G : FiniteWeightedGraph X) :
    Function.Injective (toEuclidean G) := fun _ _ h ↦ ext fun x ↦ mul_left_cancel₀
  (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (G.m_pos x)).ne')
  (congrFun (congrArg WithLp.ofLp h) x)

theorem toEuclidean_inner (G : FiniteWeightedGraph X) (f g : VertexL2 G) :
    ⟪toEuclidean G f, toEuclidean G g⟫_ℂ = ∑ x : X, star (f x) * g x * (G.m x : ℂ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  change ((Real.sqrt (G.m x) : ℂ) * g x) * star ((Real.sqrt (G.m x) : ℂ) * f x) = _
  rw [star_mul, Complex.star_def, Complex.conj_ofReal]
  calc _ = (starRingEnd ℂ) (f x) * g x *
        ((Real.sqrt (G.m x) : ℂ) * (Real.sqrt (G.m x) : ℂ)) := by ring
    _ = _ := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt (G.m_nonneg x)]

noncomputable instance (G : FiniteWeightedGraph X) : NormedAddCommGroup (VertexL2 G) where
  zero := ⟨0⟩; add f g := ⟨f.1 + g.1⟩; neg f := ⟨-f.1⟩; sub f g := ⟨f.1 - g.1⟩
  nsmul n f := ⟨n • f.1⟩; zsmul n f := ⟨n • f.1⟩
  add_assoc f g h := congrArg mk (add_assoc f.1 g.1 h.1); zero_add f := congrArg mk (zero_add f.1)
  add_zero f := congrArg mk (add_zero f.1); nsmul_zero f := congrArg mk (zero_nsmul f.1)
  nsmul_succ n f := congrArg mk (succ_nsmul f.1 n); zsmul_zero' f := congrArg mk (zero_zsmul f.1)
  zsmul_succ' n f := (by
    cases f; refine congrArg mk ?_; change ((n + 1 : ℕ) : ℤ) • _ = (n : ℤ) • _ + _
    push_cast; rw [add_zsmul, one_zsmul])
  zsmul_neg' n f := (by
    cases f; refine congrArg mk ?_; change Int.negSucc n • _ = -(((n + 1 : ℕ) : ℤ) • _)
    rw [negSucc_zsmul, natCast_zsmul])
  add_comm f g := congrArg mk (add_comm f.1 g.1)
  sub_eq_add_neg f g := congrArg mk (sub_eq_add_neg f.1 g.1)
  neg_add_cancel f := congrArg mk (neg_add_cancel f.1)
  norm f := ‖toEuclidean G f‖; dist f g := dist (toEuclidean G f) (toEuclidean G g)
  edist f g := edist (toEuclidean G f) (toEuclidean G g); dist_self _ := dist_self _
  dist_comm _ _ := dist_comm _ _; dist_triangle _ _ _ := dist_triangle _ _ _
  edist_dist _ _ := edist_dist _ _
  eq_of_dist_eq_zero h := toEuclidean_injective G (eq_of_dist_eq_zero h)
  dist_eq f g := by
    change dist (toEuclidean G f) (toEuclidean G g) = ‖toEuclidean G ⟨-f.1 + g.1⟩‖
    rw [dist_comm, dist_eq_norm]; congr 1; ext x
    change (Real.sqrt (G.m x) : ℂ) * g x - (Real.sqrt (G.m x) : ℂ) * f x =
      (Real.sqrt (G.m x) : ℂ) * (-f x + g x); ring

instance (G : FiniteWeightedGraph X) : SMul ℂ (VertexL2 G) where smul c f := ⟨c • f.1⟩
noncomputable instance (G : FiniteWeightedGraph X) : Inner ℂ (VertexL2 G) where
  inner f g := ∑ x : X, star (f x) * g x * (G.m x : ℂ)

noncomputable instance (G : FiniteWeightedGraph X) : InnerProductSpace ℂ (VertexL2 G) where
  one_smul f := congrArg mk (one_smul ℂ f.1); mul_smul a b f := congrArg mk (mul_smul a b f.1)
  smul_zero a := congrArg mk (smul_zero a); smul_add a f g := congrArg mk (smul_add a f.1 g.1)
  add_smul a b f := congrArg mk (add_smul a b f.1); zero_smul f := congrArg mk (zero_smul ℂ f.1)
  norm_smul_le a f := (by
    change ‖toEuclidean G ⟨a • f.1⟩‖ ≤ ‖a‖ * ‖toEuclidean G f‖
    have hsm : toEuclidean G ⟨a • f.1⟩ = a • toEuclidean G f := by
      ext x; simp only [toEuclidean, PiLp.smul_apply, smul_eq_mul]
      change (Real.sqrt (G.m x) : ℂ) * (a * f x) = a * ((Real.sqrt (G.m x) : ℂ) * f x); ring
    rw [hsm]; exact norm_smul_le a _)
  norm_sq_eq_re_inner f := (by
    change ‖toEuclidean G f‖ ^ 2 = RCLike.re (∑ x : X, star (f x) * f x * (G.m x : ℂ))
    rw [← toEuclidean_inner, norm_sq_eq_re_inner (𝕜 := ℂ)])
  conj_inner_symm f g := (by
    change star (∑ x : X, star (g x) * f x * (G.m x : ℂ)) = _
    rw [Complex.star_def, map_sum]; exact Finset.sum_congr rfl fun x _ ↦ by simp [mul_comm])
  add_left f₁ f₂ g := (by
    change (∑ x : X, star (f₁ x + f₂ x) * g x * (G.m x : ℂ)) =
      (∑ x : X, star (f₁ x) * g x * (G.m x : ℂ)) + ∑ x : X, star (f₂ x) * g x * (G.m x : ℂ)
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ ↦ by rw [star_add]; ring)
  smul_left f g c := by
    change (∑ x : X, star (c * f x) * g x * (G.m x : ℂ)) =
      star c * ∑ x : X, star (f x) * g x * (G.m x : ℂ)
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by rw [star_mul]; ring

@[simp, grind =] theorem zero_apply (G : FiniteWeightedGraph X) (x : X) :
    (0 : VertexL2 G) x = 0 := rfl
@[simp, grind =] theorem add_apply (G : FiniteWeightedGraph X) (f g : VertexL2 G) (x : X) :
    (f + g) x = f x + g x := rfl
@[simp, grind =] theorem neg_apply (G : FiniteWeightedGraph X) (f : VertexL2 G) (x : X) :
    (-f) x = -f x := rfl
@[simp, grind =] theorem sub_apply (G : FiniteWeightedGraph X) (f g : VertexL2 G) (x : X) :
    (f - g) x = f x - g x := rfl
@[simp, grind =] theorem smul_apply (G : FiniteWeightedGraph X) (c : ℂ) (f : VertexL2 G) (x : X) :
    (c • f) x = c * f x := rfl
theorem inner_eq (G : FiniteWeightedGraph X) (f g : VertexL2 G) :
    ⟪f, g⟫_ℂ = ∑ x : X, star (f x) * g x * (G.m x : ℂ) := rfl
theorem inner_eq_vertexInner (G : FiniteWeightedGraph X) (f g : VertexL2 G) :
    ⟪f, g⟫_ℂ = vertexInner G f g := rfl
theorem inner_ofReal (G : FiniteWeightedGraph X) (f g : X → ℝ) :
    ⟪ofReal G f, ofReal G g⟫_ℂ = ((∑ x : X, f x * g x * G.m x : ℝ) : ℂ) := by
  rw [inner_eq]; push_cast; exact Finset.sum_congr rfl fun x _ ↦ by simp

/-- Canonical unitary equivalence `VertexL2 G ≃ₗᵢ[ℂ] EuclideanSpace ℂ X`. -/
noncomputable def toEuclideanEquiv (G : FiniteWeightedGraph X) :
    VertexL2 G ≃ₗᵢ[ℂ] EuclideanSpace ℂ X where
  toFun := toEuclidean G; invFun u := ⟨fun x ↦ u x / (Real.sqrt (G.m x) : ℂ)⟩
  left_inv f := ext fun x ↦ mul_div_cancel_left₀ (f x)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (G.m_pos x)).ne')
  right_inv u := by
    ext x; exact mul_div_cancel₀ (u x)
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (G.m_pos x)).ne')
  map_add' f g := by ext x; simp [toEuclidean, PiLp.add_apply, mul_add]
  map_smul' c f := by
    ext x; simp only [toEuclidean, PiLp.smul_apply, smul_eq_mul, smul_apply, RingHom.id_apply]; ring
  norm_map' _ := rfl

noncomputable instance (G : FiniteWeightedGraph X) : FiniteDimensional ℂ (VertexL2 G) :=
  Module.Finite.equiv (toEuclideanEquiv G).symm.toLinearEquiv
noncomputable instance (G : FiniteWeightedGraph X) : CompleteSpace (VertexL2 G) :=
  FiniteDimensional.completeSpace ℂ (VertexL2 G)

/-- Continuous linear evaluation functional `f ↦ f x` on `VertexL2 G`. -/
noncomputable def evalCLM (G : FiniteWeightedGraph X) (x : X) : VertexL2 G →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f ↦ f x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
@[simp, grind =] theorem evalCLM_apply (G : FiniteWeightedGraph X) (x : X) (f : VertexL2 G) :
    evalCLM G x f = f x := rfl

theorem ofReal_eq_sum_basis (G : FiniteWeightedGraph X) (ρ : X → ℝ) :
    ofReal G ρ = ∑ y : X, (ρ y : ℂ) • basis G y := by
  ext x; conv_rhs => rw [← evalCLM_apply G x, map_sum]
  simp only [evalCLM_apply, smul_apply, ofReal_apply]
  rw [Finset.sum_eq_single x (fun y _ hy ↦ by simp [basis_apply_ne G hy.symm])
    (fun h ↦ absurd (Finset.mem_univ x) h), basis_apply_self, mul_one]

end VertexL2

namespace EdgeL2

instance (G : FiniteWeightedGraph X) : FunLike (EdgeL2 G) (EdgeSupport G) ℂ where
  coe := EdgeL2.toFun; coe_injective := by rintro ⟨_⟩ ⟨_⟩ rfl; rfl
@[ext] theorem ext {G : FiniteWeightedGraph X} {ξ η : EdgeL2 G} (h : ∀ e, ξ e = η e) :
    ξ = η := DFunLike.ext ξ η h
@[simp] theorem coe_mk (G : FiniteWeightedGraph X) (ξ : EdgeSupport G → ℂ) (e : EdgeSupport G) :
    (⟨ξ⟩ : EdgeL2 G) e = ξ e := rfl

/-- Pointwise evaluation of `ξ : EdgeL2 G` on `(x, y)`, returning `0` when `b(x, y) = 0`. -/
noncomputable def eval {G : FiniteWeightedGraph X} (ξ : EdgeL2 G) (x y : X) : ℂ := by
  classical exact if h : 0 < G.b x y then ξ ⟨(x, y), h⟩ else 0
theorem eval_def {G : FiniteWeightedGraph X} (ξ : EdgeL2 G) (x y : X) :
    ξ.eval x y = @dite _ (0 < G.b x y) (Classical.propDecidable _)
      (fun h ↦ ξ ⟨(x, y), h⟩) (fun _ ↦ 0) := rfl
theorem eval_of_pos {G : FiniteWeightedGraph X} (ξ : EdgeL2 G) {x y : X} (h : 0 < G.b x y) :
    ξ.eval x y = ξ ⟨(x, y), h⟩ := by classical simp [eval, h]
theorem eval_of_not_pos {G : FiniteWeightedGraph X} (ξ : EdgeL2 G) {x y : X}
    (h : ¬ 0 < G.b x y) : ξ.eval x y = 0 := by classical simp [eval, h]

/-- Construct an `EdgeL2 G` element from `X × X → ℂ` by restricting to `EdgeSupport G`. -/
def ofFun (G : FiniteWeightedGraph X) (ξ : X × X → ℂ) : EdgeL2 G := ⟨fun e ↦ ξ e.1⟩
@[simp, grind =] theorem ofFun_apply (G : FiniteWeightedGraph X) (ξ : X × X → ℂ)
    (e : EdgeSupport G) : ofFun G ξ e = ξ e.1 := rfl
@[simp, grind =] theorem b_mul_eval_ofFun (G : FiniteWeightedGraph X) (φ : X × X → ℂ) (x y : X) :
    (G.b x y : ℂ) * (ofFun G φ).eval x y = (G.b x y : ℂ) * φ (x, y) := by
  by_cases h : 0 < G.b x y
  · rw [eval_of_pos _ h, ofFun_apply]
  · simp [G.b_eq_zero_of_not_pos h]

theorem ext_eval {G : FiniteWeightedGraph X} {ξ η : EdgeL2 G}
    (h : ∀ x y, ξ.eval x y = η.eval x y) : ξ = η := by
  refine ext fun ⟨⟨x, y⟩, hxy⟩ ↦ ?_
  have hxy' := h x y; rwa [eval_of_pos _ hxy, eval_of_pos _ hxy] at hxy'

/-- Canonical isometric embedding of `EdgeL2 G` into `EuclideanSpace ℂ (X × X)`. -/
noncomputable def toEuclidean (G : FiniteWeightedGraph X) (ξ : EdgeL2 G) :
    EuclideanSpace ℂ (X × X) :=
  WithLp.toLp 2 (fun e ↦ (Real.sqrt (G.b e.1 e.2 / 2) : ℂ) * ξ.eval e.1 e.2)

theorem toEuclidean_injective (G : FiniteWeightedGraph X) :
    Function.Injective (toEuclidean G) := fun _ _ h ↦ ext fun ⟨⟨x, y⟩, hxy⟩ ↦ by
  have heval := mul_left_cancel₀
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (half_pos hxy)).ne')
    (congrFun (congrArg WithLp.ofLp h) (x, y))
  rwa [eval_of_pos _ hxy, eval_of_pos _ hxy] at heval

theorem toEuclidean_inner (G : FiniteWeightedGraph X) (ξ η : EdgeL2 G) :
    ⟪toEuclidean G ξ, toEuclidean G η⟫_ℂ =
      (1 / 2 : ℂ) * ∑ x : X, ∑ y : X, star (ξ.eval x y) * η.eval x y * (G.b x y : ℂ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  change ((Real.sqrt (G.b x y / 2) : ℂ) * η.eval x y) *
      star ((Real.sqrt (G.b x y / 2) : ℂ) * ξ.eval x y) = _
  have hsq : (Real.sqrt (G.b x y / 2) : ℂ) * (Real.sqrt (G.b x y / 2) : ℂ) = (G.b x y / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (G.b_nonneg x y) zero_le_two),
      Complex.ofReal_div, Complex.ofReal_ofNat]
  rw [star_mul, Complex.star_def, Complex.conj_ofReal]
  calc _ = (starRingEnd ℂ) (ξ.eval x y) * η.eval x y *
        ((Real.sqrt (G.b x y / 2) : ℂ) * (Real.sqrt (G.b x y / 2) : ℂ)) := by ring
    _ = _ := by rw [hsq, ← Complex.star_def]; ring

theorem eval_add_aux {G : FiniteWeightedGraph X} (ξ η : EdgeL2 G) (x y : X) :
    (⟨ξ.toFun + η.toFun⟩ : EdgeL2 G).eval x y = ξ.eval x y + η.eval x y := by
  by_cases h : 0 < G.b x y
  · rw [eval_of_pos _ h, eval_of_pos _ h, eval_of_pos _ h]; rfl
  · rw [eval_of_not_pos _ h, eval_of_not_pos _ h, eval_of_not_pos _ h, add_zero]

theorem eval_smul_aux {G : FiniteWeightedGraph X} (c : ℂ) (ξ : EdgeL2 G) (x y : X) :
    (⟨c • ξ.toFun⟩ : EdgeL2 G).eval x y = c * ξ.eval x y := by
  by_cases h : 0 < G.b x y
  · rw [eval_of_pos _ h, eval_of_pos _ h]; rfl
  · rw [eval_of_not_pos _ h, eval_of_not_pos _ h, mul_zero]

noncomputable instance (G : FiniteWeightedGraph X) : NormedAddCommGroup (EdgeL2 G) where
  zero := ⟨0⟩; add ξ η := ⟨ξ.1 + η.1⟩; neg ξ := ⟨-ξ.1⟩; sub ξ η := ⟨ξ.1 - η.1⟩
  nsmul n ξ := ⟨n • ξ.1⟩; zsmul n ξ := ⟨n • ξ.1⟩
  add_assoc ξ η ζ := congrArg mk (add_assoc ξ.1 η.1 ζ.1); zero_add ξ := congrArg mk (zero_add ξ.1)
  add_zero ξ := congrArg mk (add_zero ξ.1); nsmul_zero ξ := congrArg mk (zero_nsmul ξ.1)
  nsmul_succ n ξ := congrArg mk (succ_nsmul ξ.1 n); zsmul_zero' ξ := congrArg mk (zero_zsmul ξ.1)
  zsmul_succ' n ξ := (by
    cases ξ; refine congrArg mk ?_; change ((n + 1 : ℕ) : ℤ) • _ = (n : ℤ) • _ + _
    push_cast; rw [add_zsmul, one_zsmul])
  zsmul_neg' n ξ := (by
    cases ξ; refine congrArg mk ?_; change Int.negSucc n • _ = -(((n + 1 : ℕ) : ℤ) • _)
    rw [negSucc_zsmul, natCast_zsmul])
  add_comm ξ η := congrArg mk (add_comm ξ.1 η.1)
  sub_eq_add_neg ξ η := congrArg mk (sub_eq_add_neg ξ.1 η.1)
  neg_add_cancel ξ := congrArg mk (neg_add_cancel ξ.1)
  norm ξ := ‖toEuclidean G ξ‖; dist ξ η := dist (toEuclidean G ξ) (toEuclidean G η)
  edist ξ η := edist (toEuclidean G ξ) (toEuclidean G η); dist_self _ := dist_self _
  dist_comm _ _ := dist_comm _ _; dist_triangle _ _ _ := dist_triangle _ _ _
  edist_dist _ _ := edist_dist _ _
  eq_of_dist_eq_zero h := toEuclidean_injective G (eq_of_dist_eq_zero h)
  dist_eq ξ η := by
    change dist (toEuclidean G ξ) (toEuclidean G η) = ‖toEuclidean G ⟨-ξ.1 + η.1⟩‖
    rw [dist_comm, dist_eq_norm]; congr 1; ext ⟨x, y⟩
    change (toEuclidean G η).ofLp (x, y) - (toEuclidean G ξ).ofLp (x, y) =
      (Real.sqrt (G.b x y / 2) : ℂ) * (⟨-ξ.1 + η.1⟩ : EdgeL2 G).eval x y
    by_cases h : 0 < G.b x y
    · simp only [toEuclidean]; rw [eval_of_pos _ h, eval_of_pos _ h, eval_of_pos _ h]
      change _ = (Real.sqrt (G.b x y / 2) : ℂ) * (-ξ _ + η _); ring
    · simp [toEuclidean, eval_of_not_pos _ h]

instance (G : FiniteWeightedGraph X) : SMul ℂ (EdgeL2 G) where smul c ξ := ⟨c • ξ.1⟩
noncomputable instance (G : FiniteWeightedGraph X) : Inner ℂ (EdgeL2 G) where
  inner ξ η := (1 / 2 : ℂ) * ∑ x : X, ∑ y : X, star (ξ.eval x y) * η.eval x y * (G.b x y : ℂ)

noncomputable instance (G : FiniteWeightedGraph X) : InnerProductSpace ℂ (EdgeL2 G) where
  one_smul ξ := congrArg mk (one_smul ℂ ξ.1); mul_smul a b ξ := congrArg mk (mul_smul a b ξ.1)
  smul_zero a := congrArg mk (smul_zero a); smul_add a ξ η := congrArg mk (smul_add a ξ.1 η.1)
  add_smul a b ξ := congrArg mk (add_smul a b ξ.1); zero_smul ξ := congrArg mk (zero_smul ℂ ξ.1)
  norm_smul_le a ξ := (by
    change ‖toEuclidean G ⟨a • ξ.1⟩‖ ≤ ‖a‖ * ‖toEuclidean G ξ‖
    have hsm : toEuclidean G ⟨a • ξ.1⟩ = a • toEuclidean G ξ := by
      ext ⟨x, y⟩; change (Real.sqrt (G.b x y / 2) : ℂ) * (⟨a • ξ.1⟩ : EdgeL2 G).eval x y =
        a * ((Real.sqrt (G.b x y / 2) : ℂ) * ξ.eval x y); rw [eval_smul_aux]; ring
    rw [hsm]; exact norm_smul_le a _)
  norm_sq_eq_re_inner ξ := (by
    change ‖toEuclidean G ξ‖ ^ 2 = RCLike.re
      ((1 / 2 : ℂ) * ∑ x : X, ∑ y : X, star (ξ.eval x y) * ξ.eval x y * (G.b x y : ℂ))
    rw [← toEuclidean_inner, norm_sq_eq_re_inner (𝕜 := ℂ)])
  conj_inner_symm ξ η := (by
    change star ((1 / 2 : ℂ) * ∑ x : X, ∑ y : X, star (η.eval x y) * ξ.eval x y * (G.b x y : ℂ)) =
      _
    rw [Complex.star_def, map_mul, show (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 by
      simp only [one_div, map_inv₀, map_ofNat]]
    congr 1; simp_rw [map_sum]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by simp [mul_comm])
  add_left ξ₁ ξ₂ η := (by
    change (1 / 2 : ℂ) * ∑ x : X, ∑ y : X,
        star ((⟨ξ₁.1 + ξ₂.1⟩ : EdgeL2 G).eval x y) * η.eval x y * (G.b x y : ℂ) =
      (1 / 2 : ℂ) * ∑ x : X, ∑ y : X, star (ξ₁.eval x y) * η.eval x y * (G.b x y : ℂ) +
      (1 / 2 : ℂ) * ∑ x : X, ∑ y : X, star (ξ₂.eval x y) * η.eval x y * (G.b x y : ℂ)
    rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [eval_add_aux, star_add]; ring)
  smul_left ξ η c := by
    change (1 / 2 : ℂ) * ∑ x : X, ∑ y : X,
        star ((⟨c • ξ.1⟩ : EdgeL2 G).eval x y) * η.eval x y * (G.b x y : ℂ) =
      star c * ((1 / 2 : ℂ) * ∑ x : X, ∑ y : X, star (ξ.eval x y) * η.eval x y * (G.b x y : ℂ))
    rw [mul_left_comm (star c) (1 / 2 : ℂ)]; congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [eval_smul_aux, star_mul]; ring

@[simp, grind =] theorem zero_apply (G : FiniteWeightedGraph X) (e : EdgeSupport G) :
    (0 : EdgeL2 G) e = 0 := rfl
@[simp, grind =] theorem add_apply (G : FiniteWeightedGraph X) (ξ η : EdgeL2 G)
    (e : EdgeSupport G) : (ξ + η) e = ξ e + η e := rfl
@[simp, grind =] theorem neg_apply (G : FiniteWeightedGraph X) (ξ : EdgeL2 G)
    (e : EdgeSupport G) : (-ξ) e = -ξ e := rfl
@[simp, grind =] theorem sub_apply (G : FiniteWeightedGraph X) (ξ η : EdgeL2 G)
    (e : EdgeSupport G) : (ξ - η) e = ξ e - η e := rfl
@[simp, grind =] theorem smul_apply (G : FiniteWeightedGraph X) (c : ℂ) (ξ : EdgeL2 G)
    (e : EdgeSupport G) : (c • ξ) e = c * ξ e := rfl
@[simp, grind =] theorem eval_zero (G : FiniteWeightedGraph X) (x y : X) :
    (0 : EdgeL2 G).eval x y = 0 := by by_cases h : 0 < G.b x y <;> simp [eval, h]
@[simp, grind =] theorem eval_add (G : FiniteWeightedGraph X) (ξ η : EdgeL2 G) (x y : X) :
    (ξ + η).eval x y = ξ.eval x y + η.eval x y := eval_add_aux ξ η x y
@[simp, grind =] theorem eval_neg (G : FiniteWeightedGraph X) (ξ : EdgeL2 G) (x y : X) :
    (-ξ).eval x y = -ξ.eval x y := by
  by_cases h : 0 < G.b x y
  · rw [eval_of_pos _ h, eval_of_pos _ h, neg_apply]
  · rw [eval_of_not_pos _ h, eval_of_not_pos _ h, neg_zero]
@[simp, grind =] theorem eval_sub (G : FiniteWeightedGraph X) (ξ η : EdgeL2 G) (x y : X) :
    (ξ - η).eval x y = ξ.eval x y - η.eval x y := by
  rw [sub_eq_add_neg, eval_add, eval_neg, sub_eq_add_neg]
@[simp, grind =] theorem eval_smul (G : FiniteWeightedGraph X) (c : ℂ) (ξ : EdgeL2 G) (x y : X) :
    (c • ξ).eval x y = c * ξ.eval x y := eval_smul_aux c ξ x y

theorem inner_eq (G : FiniteWeightedGraph X) (ξ η : EdgeL2 G) :
    ⟪ξ, η⟫_ℂ = (1 / 2 : ℂ) * ∑ x : X, ∑ y : X, star (ξ.eval x y) * η.eval x y * (G.b x y : ℂ) := rfl
theorem inner_eq_edgeInner (G : FiniteWeightedGraph X) (ξ η : EdgeL2 G) :
    ⟪ξ, η⟫_ℂ = edgeInner G (fun e ↦ ξ.eval e.1 e.2) (fun e ↦ η.eval e.1 e.2) := rfl

/-- Isometric linear embedding `EdgeL2 G →ₗᵢ[ℂ] EuclideanSpace ℂ (X × X)`. -/
noncomputable def toEuclideanIsometry (G : FiniteWeightedGraph X) :
    EdgeL2 G →ₗᵢ[ℂ] EuclideanSpace ℂ (X × X) where
  toFun := toEuclidean G; map_add' ξ η := by ext ⟨x, y⟩; simp [toEuclidean, PiLp.add_apply, mul_add]
  map_smul' c ξ := by
    ext ⟨x, y⟩; simp only [toEuclidean, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    change (Real.sqrt (G.b x y / 2) : ℂ) * (c • ξ).eval x y =
      c * ((Real.sqrt (G.b x y / 2) : ℂ) * ξ.eval x y)
    rw [eval_smul]; ring
  norm_map' _ := rfl

noncomputable instance (G : FiniteWeightedGraph X) : FiniteDimensional ℂ (EdgeL2 G) :=
  Module.Finite.of_injective (toEuclideanIsometry G).toLinearMap (toEuclideanIsometry G).injective
noncomputable instance (G : FiniteWeightedGraph X) : CompleteSpace (EdgeL2 G) :=
  FiniteDimensional.completeSpace ℂ (EdgeL2 G)

end EdgeL2

/-! ### Graph Laplacian, discrete gradient, and heat semigroup -/

namespace FiniteWeightedGraph

/-- Positive-semidefinite graph Laplacian `(L f)(x) = (1 / m(x)) ∑ y, b(x, y) (f(x) - f(y))`. -/
noncomputable def laplacian (G : FiniteWeightedGraph X) : VertexL2 G →ₗ[ℂ] VertexL2 G where
  toFun f := ⟨fun x ↦ (G.m x : ℂ)⁻¹ * ∑ y : X, (G.b x y : ℂ) * (f x - f y)⟩
  map_add' f g := VertexL2.ext fun x ↦ by
    change (G.m x : ℂ)⁻¹ * ∑ y : X, (G.b x y : ℂ) * ((f x + g x) - (f y + g y)) = _
    simp_rw [add_sub_add_comm, mul_add, Finset.sum_add_distrib, mul_add]; rfl
  map_smul' c f := VertexL2.ext fun x ↦ by
    change (G.m x : ℂ)⁻¹ * ∑ y : X, (G.b x y : ℂ) * (c * f x - c * f y) =
      c * ((G.m x : ℂ)⁻¹ * ∑ y : X, (G.b x y : ℂ) * (f x - f y))
    simp_rw [← mul_sub, mul_left_comm _ c, ← Finset.mul_sum, mul_left_comm]

theorem laplacian_def (G : FiniteWeightedGraph X) (f : VertexL2 G) (x : X) :
    G.laplacian f x = (G.m x : ℂ)⁻¹ * ∑ y : X, (G.b x y : ℂ) * (f x - f y) := rfl
@[simp, grind =] theorem laplacian_apply (G : FiniteWeightedGraph X) (f : VertexL2 G) (x : X) :
    G.laplacian f x = (G.m x : ℂ)⁻¹ * ∑ y : X, (G.b x y : ℂ) * (f x - f y) := rfl

/-- Real-valued graph Laplacian `(L_ℝ f)(x) = (1 / m(x)) ∑ y, b(x, y) (f(x) - f(y))`. -/
noncomputable def laplacianReal (G : FiniteWeightedGraph X) (f : X → ℝ) (x : X) : ℝ :=
  (G.m x)⁻¹ * ∑ y : X, G.b x y * (f x - f y)
theorem laplacianReal_def (G : FiniteWeightedGraph X) (f : X → ℝ) (x : X) :
    G.laplacianReal f x = (G.m x)⁻¹ * ∑ y : X, G.b x y * (f x - f y) := rfl
theorem ofReal_laplacianReal (G : FiniteWeightedGraph X) (f : X → ℝ) :
    VertexL2.ofReal G (G.laplacianReal f) = G.laplacian (VertexL2.ofReal G f) := by
  ext x; simp [laplacianReal_def]
@[simp, grind =] theorem laplacian_star (G : FiniteWeightedGraph X) (f : VertexL2 G) :
    G.laplacian (star f) = star (G.laplacian f) := by ext x; simp
theorem laplacian_const (G : FiniteWeightedGraph X) (c : ℂ) :
    G.laplacian (VertexL2.ofFun G (fun _ ↦ c)) = 0 := by ext x; simp

/-- Continuous linear map version of `G.laplacian`. -/
noncomputable def laplacianCLM (G : FiniteWeightedGraph X) : VertexL2 G →L[ℂ] VertexL2 G :=
  G.laplacian.toContinuousLinearMap
@[simp, grind =] theorem laplacianCLM_apply (G : FiniteWeightedGraph X) (f : VertexL2 G) :
    G.laplacianCLM f = G.laplacian f := rfl

/-- Discrete gradient `∂ : ℓ²(X, m) → ℓ²(X × X, b/2)` defined by `(∂ f)(x, y) = f(x) - f(y)`. -/
def grad (G : FiniteWeightedGraph X) : VertexL2 G →ₗ[ℂ] EdgeL2 G where
  toFun f := ⟨fun e ↦ f e.1.1 - f e.1.2⟩
  map_add' f g := EdgeL2.ext fun e ↦ by
    change (f e.1.1 + g e.1.1) - (f e.1.2 + g e.1.2) = (f e.1.1 - f e.1.2) + (g e.1.1 - g e.1.2)
    ring
  map_smul' c f := EdgeL2.ext fun e ↦ by
    rw [EdgeL2.coe_mk, EdgeL2.smul_apply]
    change c * f e.1.1 - c * f e.1.2 = c * (f e.1.1 - f e.1.2); ring

theorem grad_def (G : FiniteWeightedGraph X) (f : VertexL2 G) (e : EdgeSupport G) :
    G.grad f e = f e.1.1 - f e.1.2 := rfl
@[simp, grind =] theorem grad_apply (G : FiniteWeightedGraph X) (f : VertexL2 G)
    (e : EdgeSupport G) : G.grad f e = f e.1.1 - f e.1.2 := rfl
theorem grad_eval_of_pos (G : FiniteWeightedGraph X) (f : VertexL2 G) {x y : X}
    (h : 0 < G.b x y) : (G.grad f).eval x y = f x - f y := by
  rw [EdgeL2.eval_of_pos _ h, grad_apply]
@[simp, grind =] theorem b_mul_grad_eval (G : FiniteWeightedGraph X) (f : VertexL2 G) (x y : X) :
    (G.b x y : ℂ) * (G.grad f).eval x y = (G.b x y : ℂ) * (f x - f y) := by
  by_cases h : 0 < G.b x y
  · rw [grad_eval_of_pos G f h]
  · simp [G.b_eq_zero_of_not_pos h]

/-- Integration by parts: `⟨∂ f, ∂ g⟩_{b/2} = ⟨f, L g⟩_m`. -/
theorem inner_grad_eq_inner_laplacian (G : FiniteWeightedGraph X) (f g : VertexL2 G) :
    ⟪G.grad f, G.grad g⟫_ℂ = ⟪f, G.laplacian g⟫_ℂ := by
  have hrhs : ⟪f, G.laplacian g⟫_ℂ =
      ∑ x : X, ∑ y : X, (G.b x y : ℂ) * star (f x) * (g x - g y) := by
    rw [VertexL2.inner_eq]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [laplacian_apply, mul_assoc, mul_comm ((G.m x : ℂ)⁻¹), ← mul_assoc, ← mul_assoc,
      mul_assoc _ (G.m x : ℂ)⁻¹, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (G.m_ne_zero x)),
      mul_one, Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring
  have hswap : (∑ x : X, ∑ y : X, (G.b x y : ℂ) * star (f x) * (g x - g y)) =
      ∑ x : X, ∑ y : X, (G.b x y : ℂ) * star (f y) * (g y - g x) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ ↦
      Finset.sum_congr rfl fun y _ ↦ by rw [G.b_symm y x]
  have hlhs : ⟪G.grad f, G.grad g⟫_ℂ =
      (1 / 2 : ℂ) * ∑ x : X, ∑ y : X, (G.b x y : ℂ) * star (f x - f y) * (g x - g y) := by
    rw [EdgeL2.inner_eq]; congr 1
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases h : 0 < G.b x y
    · rw [grad_eval_of_pos G f h, grad_eval_of_pos G g h]; ring
    · simp [G.b_eq_zero_of_not_pos h]
  rw [hrhs, hlhs, show (∑ x : X, ∑ y : X, (G.b x y : ℂ) * star (f x) * (g x - g y)) =
      (1 / 2 : ℂ) * ((∑ x : X, ∑ y : X, (G.b x y : ℂ) * star (f x) * (g x - g y)) +
        ∑ x : X, ∑ y : X, (G.b x y : ℂ) * star (f y) * (g y - g x)) by rw [← hswap]; ring]
  congr 1; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun y _ ↦ by rw [star_sub]; ring

/-- Operator factorization `L = ∂* ∘ ∂`. -/
theorem laplacian_eq_grad_adjoint_comp_grad (G : FiniteWeightedGraph X) :
    G.laplacian = G.grad.adjoint.comp G.grad := by
  refine LinearMap.ext fun f ↦ ext_inner_left ℂ fun v ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
  exact (G.inner_grad_eq_inner_laplacian v f).symm

theorem laplacian_isSymmetric (G : FiniteWeightedGraph X) : G.laplacian.IsSymmetric := fun f g ↦ by
  nth_rw 1 [laplacian_eq_grad_adjoint_comp_grad]
  rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left]
  exact G.inner_grad_eq_inner_laplacian f g

theorem laplacianCLM_isSelfAdjoint (G : FiniteWeightedGraph X) : IsSelfAdjoint G.laplacianCLM :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr G.laplacian_isSymmetric

theorem inner_laplacian_self_nonneg (G : FiniteWeightedGraph X) (f : VertexL2 G) :
    0 ≤ (⟪f, G.laplacian f⟫_ℂ).re := by
  rw [← inner_grad_eq_inner_laplacian]
  exact inner_self_nonneg (𝕜 := ℂ) (x := G.grad f)

theorem inner_laplacian_self_im (G : FiniteWeightedGraph X) (f : VertexL2 G) :
    (⟪f, G.laplacian f⟫_ℂ).im = 0 := by
  rw [← inner_grad_eq_inner_laplacian]; exact inner_self_im (𝕜 := ℂ) (G.grad f)

/-- Explicit formula for the adjoint `∂*` of the discrete gradient. -/
theorem grad_adjoint_apply (G : FiniteWeightedGraph X) (ξ : EdgeL2 G) (x : X) :
    G.grad.adjoint ξ x =
      (2 * G.m x : ℂ)⁻¹ * ∑ y : X, (G.b x y : ℂ) * (ξ.eval x y - ξ.eval y x) := by
  let ψ : VertexL2 G :=
    ⟨fun z ↦ (2 * G.m z : ℂ)⁻¹ * ∑ y : X, (G.b z y : ℂ) * (ξ.eval z y - ξ.eval y z)⟩
  have hEq : G.grad.adjoint ξ = ψ := by
    refine ext_inner_left ℂ fun f ↦ ?_
    rw [LinearMap.adjoint_inner_right]
    change (1 / 2 : ℂ) * ∑ z : X, ∑ y : X,
          star ((G.grad f).eval z y) * ξ.eval z y * (G.b z y : ℂ) =
      ∑ z : X, star (f z) * (ψ z) * (G.m z : ℂ)
    have hlhs : (1 / 2 : ℂ) * ∑ z : X, ∑ y : X,
          star ((G.grad f).eval z y) * ξ.eval z y * (G.b z y : ℂ) =
        (1 / 2 : ℂ) * ∑ z : X, ∑ y : X, (G.b z y : ℂ) * star (f z) * (ξ.eval z y - ξ.eval y z) := by
      have h1 : (∑ z : X, ∑ y : X, star ((G.grad f).eval z y) * ξ.eval z y * (G.b z y : ℂ)) =
          ∑ z : X, ∑ y : X, (G.b z y : ℂ) * star (f z - f y) * ξ.eval z y :=
        Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦ by
          by_cases h : 0 < G.b z y
          · rw [grad_eval_of_pos G f h]; ring
          · simp [G.b_eq_zero_of_not_pos h]
      rw [h1]; congr 1; simp_rw [star_sub, mul_sub, sub_mul, Finset.sum_sub_distrib]; congr 1
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun z _ ↦
        Finset.sum_congr rfl fun y _ ↦ by rw [G.b_symm y z]
    rw [hlhs, Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hm : (G.m z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (G.m_ne_zero z)
    rw [show (∑ y : X, (G.b z y : ℂ) * star (f z) * (ξ.eval z y - ξ.eval y z)) =
        star (f z) * ∑ y : X, (G.b z y : ℂ) * (ξ.eval z y - ξ.eval y z) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring]
    dsimp [ψ]; field_simp [hm]
  exact DFunLike.congr_fun hEq x

/-- The heat semigroup `P_t = exp(-t L)` on `VertexL2 G`. -/
noncomputable def heatSemigroup (G : FiniteWeightedGraph X) (t : ℝ) :
    VertexL2 G →L[ℂ] VertexL2 G := NormedSpace.exp ((-t) • G.laplacianCLM)
theorem heatSemigroup_def (G : FiniteWeightedGraph X) (t : ℝ) :
    G.heatSemigroup t = NormedSpace.exp ((-t) • G.laplacianCLM) := rfl
@[simp, grind =] theorem heatSemigroup_zero (G : FiniteWeightedGraph X) :
    G.heatSemigroup 0 = 1 := by simp [heatSemigroup_def]

theorem heatSemigroup_add (G : FiniteWeightedGraph X) (s t : ℝ) :
    G.heatSemigroup (s + t) = (G.heatSemigroup s).comp (G.heatSemigroup t) := by
  let A := VertexL2 G →L[ℂ] VertexL2 G
  rw [heatSemigroup_def, heatSemigroup_def, heatSemigroup_def, neg_add, add_smul]
  exact NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) (𝔸 := A)
    (((Commute.refl G.laplacianCLM).smul_left (-s)).smul_right (-t))
    ((NormedSpace.expSeries_radius_eq_top ℂ A).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℂ A).symm ▸ edist_lt_top _ _)

theorem heatSemigroup_isSelfAdjoint (G : FiniteWeightedGraph X) (t : ℝ) :
    IsSelfAdjoint (G.heatSemigroup t) := by
  rw [heatSemigroup_def]; refine IsSelfAdjoint.exp ?_
  rw [IsSelfAdjoint, ← Complex.coe_smul (-t) G.laplacianCLM, star_smul,
    G.laplacianCLM_isSelfAdjoint.star_eq, Complex.star_def, Complex.conj_ofReal]
@[simp] theorem heatSemigroup_adjoint (G : FiniteWeightedGraph X) (t : ℝ) :
    (G.heatSemigroup t).adjoint = G.heatSemigroup t := (G.heatSemigroup_isSelfAdjoint t).adjoint_eq
theorem heatSemigroup_inner_comm (G : FiniteWeightedGraph X) (t : ℝ) (f g : VertexL2 G) :
    ⟪G.heatSemigroup t f, g⟫_ℂ = ⟪f, G.heatSemigroup t g⟫_ℂ :=
  (G.heatSemigroup_isSelfAdjoint t).isSymmetric f g
theorem laplacianCLM_comm_heatSemigroup (G : FiniteWeightedGraph X) (t : ℝ) :
    Commute G.laplacianCLM (G.heatSemigroup t) := by
  rw [heatSemigroup_def]; exact ((Commute.refl G.laplacianCLM).smul_right (-t)).exp_right
theorem laplacian_heatSemigroup_apply (G : FiniteWeightedGraph X) (t : ℝ) (f : VertexL2 G) :
    G.laplacian (G.heatSemigroup t f) = G.heatSemigroup t (G.laplacian f) :=
  DFunLike.congr_fun (G.laplacianCLM_comm_heatSemigroup t).eq f

theorem hasDerivAt_heatSemigroup (G : FiniteWeightedGraph X) (t : ℝ) :
    HasDerivAt G.heatSemigroup (-(G.laplacianCLM.comp (G.heatSemigroup t))) t := by
  have hcomp := (hasDerivAt_exp_smul_const' G.laplacianCLM (-t)).scomp t (hasDerivAt_neg t)
  rw [show ((fun u : ℝ ↦ NormedSpace.exp (u • G.laplacianCLM)) ∘ Neg.neg) = G.heatSemigroup from
    funext fun u ↦ rfl] at hcomp
  convert hcomp using 1
  rw [← ContinuousLinearMap.mul_def, neg_one_smul, heatSemigroup_def]

theorem hasDerivAt_heatSemigroup_apply (G : FiniteWeightedGraph X) (f : VertexL2 G) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ G.heatSemigroup s f) (-(G.laplacian (G.heatSemigroup t f))) t := by
  let ev : (VertexL2 G →L[ℂ] VertexL2 G) →L[ℝ] VertexL2 G :=
    (ContinuousLinearMap.apply ℂ (VertexL2 G) f).restrictScalars ℝ
  simpa only [Function.comp_def, ev, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.apply_apply, map_neg, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply, laplacianCLM_apply] using
    ev.hasFDerivAt.comp_hasDerivAt t (G.hasDerivAt_heatSemigroup t)

theorem hasDerivAt_heatSemigroup_eval (G : FiniteWeightedGraph X) (f : VertexL2 G)
    (x : X) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ G.heatSemigroup s f x) (-(G.laplacian (G.heatSemigroup t f) x)) t := by
  let ev : VertexL2 G →L[ℝ] ℂ := (VertexL2.evalCLM G x).restrictScalars ℝ
  simpa only [Function.comp_def, ev, ContinuousLinearMap.coe_restrictScalars',
    VertexL2.evalCLM_apply, map_neg] using
    ev.hasFDerivAt.comp_hasDerivAt t (G.hasDerivAt_heatSemigroup_apply f t)

theorem heatSemigroup_const (G : FiniteWeightedGraph X) (c : ℂ) (t : ℝ) :
    G.heatSemigroup t (VertexL2.ofFun G (fun _ ↦ c)) = VertexL2.ofFun G (fun _ ↦ c) := by
  let f₀ := VertexL2.ofFun G (fun _ ↦ c)
  have hderiv : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ G.heatSemigroup u f₀) 0 s := fun s ↦ by
    have h := G.hasDerivAt_heatSemigroup_apply f₀ s
    rwa [G.laplacian_heatSemigroup_apply, G.laplacian_const, map_zero, neg_zero] at h
  simpa using is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0

theorem heatSemigroup_ones (G : FiniteWeightedGraph X) (t : ℝ) :
    G.heatSemigroup t (VertexL2.ones G) = VertexL2.ones G := G.heatSemigroup_const 1 t

private lemma laplacianCLM_pow_star (G : FiniteWeightedGraph X) (k : ℕ) (f : VertexL2 G) :
    (G.laplacianCLM ^ k) (star f) = star ((G.laplacianCLM ^ k) f) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
      laplacianCLM_apply, G.laplacian_star, ← laplacianCLM_apply,
      ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ']

private lemma hasSum_exp_real (G : FiniteWeightedGraph X) (T : VertexL2 G →L[ℂ] VertexL2 G) :
    HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ • (T ^ k)) (NormedSpace.exp T) := by
  simpa using (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) T)

theorem heatSemigroup_star (G : FiniteWeightedGraph X) (t : ℝ) (f : VertexL2 G) :
    G.heatSemigroup t (star f) = star (G.heatSemigroup t f) := by
  have hsum := hasSum_exp_real G ((-t) • G.laplacianCLM)
  have hstarCont : Continuous (Star.star : VertexL2 G → VertexL2 G) := by
    refine Isometry.continuous fun g₁ g₂ ↦ ?_
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]; congr 1
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℂ),
      norm_sq_eq_re_inner (𝕜 := ℂ), VertexL2.inner_eq, VertexL2.inner_eq]
    congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_; simp [star_sub, mul_comm]
  let starHom : VertexL2 G →+ VertexL2 G :=
    { toFun := Star.star, map_zero' := VertexL2.ext fun _ ↦ star_zero _,
      map_add' := fun g₁ g₂ ↦ VertexL2.ext fun x ↦ star_add (g₁ x) (g₂ x) }
  let ev1 : (VertexL2 G →L[ℂ] VertexL2 G) →L[ℝ] VertexL2 G :=
    (ContinuousLinearMap.apply ℂ (VertexL2 G) (star f)).restrictScalars ℝ
  let ev2 : (VertexL2 G →L[ℂ] VertexL2 G) →L[ℝ] VertexL2 G :=
    (ContinuousLinearMap.apply ℂ (VertexL2 G) f).restrictScalars ℝ
  refine (hsum.map ev1 ev1.continuous).unique
    (((hsum.map ev2 ev2.continuous).map starHom hstarCont).congr_fun fun k ↦ ?_)
  change (k.factorial : ℝ)⁻¹ • (((-t) • G.laplacianCLM) ^ k) (star f) =
    star ((k.factorial : ℝ)⁻¹ • (((-t) • G.laplacianCLM) ^ k) f)
  simp_rw [smul_pow, FunLike.coe_smul, Pi.smul_apply]
  rw [laplacianCLM_pow_star, smul_smul, smul_smul]; ext x
  change (((k.factorial : ℝ)⁻¹ * (-t) ^ k : ℝ) : ℂ) * star ((G.laplacianCLM ^ k) f x) =
    starRingEnd ℂ ((((k.factorial : ℝ)⁻¹ * (-t) ^ k : ℝ) : ℂ) * (G.laplacianCLM ^ k) f x)
  rw [map_mul, Complex.conj_ofReal, Complex.star_def]

/-- Real-valued action of the heat semigroup `P_t ρ` for `ρ : X → ℝ`. -/
noncomputable def heatSemigroupReal (G : FiniteWeightedGraph X) (t : ℝ) (ρ : X → ℝ)
    (x : X) : ℝ := (G.heatSemigroup t (VertexL2.ofReal G ρ) x).re
theorem heatSemigroupReal_def (G : FiniteWeightedGraph X) (t : ℝ) (ρ : X → ℝ) (x : X) :
    G.heatSemigroupReal t ρ x = (G.heatSemigroup t (VertexL2.ofReal G ρ) x).re := rfl

theorem ofReal_heatSemigroupReal (G : FiniteWeightedGraph X) (t : ℝ) (ρ : X → ℝ) :
    VertexL2.ofReal G (G.heatSemigroupReal t ρ) = G.heatSemigroup t (VertexL2.ofReal G ρ) := by
  have hfix : star (G.heatSemigroup t (VertexL2.ofReal G ρ)) =
      G.heatSemigroup t (VertexL2.ofReal G ρ) := by
    rw [← G.heatSemigroup_star]; exact congrArg (G.heatSemigroup t) (by ext x; simp)
  ext x; exact Complex.ext (by simp [heatSemigroupReal_def])
    (by simp [Complex.conj_eq_iff_im.mp (DFunLike.congr_fun hfix x)])

@[simp, grind =] theorem heatSemigroupReal_zero (G : FiniteWeightedGraph X) (ρ : X → ℝ) :
    G.heatSemigroupReal 0 ρ = ρ := by ext x; simp [heatSemigroupReal_def]
theorem heatSemigroupReal_add (G : FiniteWeightedGraph X) (s t : ℝ) (ρ : X → ℝ) :
    G.heatSemigroupReal (s + t) ρ = G.heatSemigroupReal s (G.heatSemigroupReal t ρ) := by
  ext x; rw [heatSemigroupReal_def, heatSemigroup_add, ContinuousLinearMap.comp_apply,
    ← G.ofReal_heatSemigroupReal t ρ]; rfl
theorem heatSemigroupReal_const (G : FiniteWeightedGraph X) (c : ℝ) (t : ℝ) :
    G.heatSemigroupReal t (fun _ ↦ c) = fun _ ↦ c := by
  ext x; rw [heatSemigroupReal_def]
  change (G.heatSemigroup t (VertexL2.ofFun G (fun _ ↦ (c : ℂ))) x).re = c
  rw [G.heatSemigroup_const]; simp

@[simp] theorem heatSemigroupReal_sub (G : FiniteWeightedGraph X) (t : ℝ) (ρ σ : X → ℝ) :
    G.heatSemigroupReal t (fun x ↦ ρ x - σ x) =
      fun x ↦ G.heatSemigroupReal t ρ x - G.heatSemigroupReal t σ x := by
  ext x; simp [heatSemigroupReal_def, show VertexL2.ofReal G (fun y ↦ ρ y - σ y) =
    VertexL2.ofReal G ρ - VertexL2.ofReal G σ by ext y; simp, map_sub]

@[simp] theorem heatSemigroupReal_smul (G : FiniteWeightedGraph X) (t c : ℝ) (ρ : X → ℝ) :
    G.heatSemigroupReal t (fun x ↦ c * ρ x) = fun x ↦ c * G.heatSemigroupReal t ρ x := by
  ext x; have hsm : VertexL2.ofReal G (fun y ↦ c * ρ y) = (c : ℂ) • VertexL2.ofReal G ρ := by
    ext y; change ((c * ρ y : ℝ) : ℂ) = (c : ℂ) * (ρ y : ℂ); rw [Complex.ofReal_mul]
  rw [heatSemigroupReal_def, hsm, map_smul, VertexL2.smul_apply, Complex.re_ofReal_mul]; rfl

theorem hasDerivAt_heatSemigroupReal (G : FiniteWeightedGraph X) (ρ : X → ℝ) (x : X) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ G.heatSemigroupReal s ρ x)
      (-(G.laplacianReal (G.heatSemigroupReal t ρ) x)) t := by
  convert Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    (G.hasDerivAt_heatSemigroup_eval (VertexL2.ofReal G ρ) x t) using 1
  · ext s; rfl
  · rw [← G.ofReal_heatSemigroupReal t ρ, ← G.ofReal_laplacianReal]; rfl

theorem vertexInner_ofReal_heatSemigroupReal (G : FiniteWeightedGraph X) (t : ℝ) (ρ σ : X → ℝ) :
    ∑ x : X, ρ x * G.heatSemigroupReal t σ x * G.m x =
      ∑ x : X, G.heatSemigroupReal t ρ x * σ x * G.m x := by
  have h := congrArg Complex.re
    (G.heatSemigroup_inner_comm t (VertexL2.ofReal G ρ) (VertexL2.ofReal G σ))
  rw [← G.ofReal_heatSemigroupReal t ρ, ← G.ofReal_heatSemigroupReal t σ,
    VertexL2.inner_ofReal, VertexL2.inner_ofReal, Complex.ofReal_re, Complex.ofReal_re] at h
  exact h.symm

/-- Nonnegativity preservation (`0 ≤ ρ → 0 ≤ P_t ρ` for `t ≥ 0`) and lower bound
`exp(-t M) ρ(x) ≤ P_t ρ(x)`. -/
theorem exp_neg_mul_le_heatSemigroupReal (G : FiniteWeightedGraph X) {t : ℝ} (ht : 0 ≤ t)
    {ρ : X → ℝ} (hρ : ∀ x, 0 ≤ ρ x) (x : X) :
    Real.exp (-t * ∑ z : X, (G.m z)⁻¹ * ∑ y : X, G.b z y) * ρ x ≤
      G.heatSemigroupReal t ρ x := by
  let M : ℝ := ∑ z : X, (G.m z)⁻¹ * ∑ y : X, G.b z y
  let A : VertexL2 G →L[ℂ] VertexL2 G :=
    (M : ℂ) • (1 : VertexL2 G →L[ℂ] VertexL2 G) - G.laplacianCLM
  have hA_nonneg : ∀ f : X → ℝ, (∀ z, 0 ≤ f z) →
      (∀ z, 0 ≤ (A (VertexL2.ofReal G f) z).re) ∧
        VertexL2.ofReal G (fun z ↦ (A (VertexL2.ofReal G f) z).re) = A (VertexL2.ofReal G f) := by
    intro f hf
    have hEq : A (VertexL2.ofReal G f) = VertexL2.ofReal G (fun z ↦
        (M - (G.m z)⁻¹ * ∑ y : X, G.b z y) * f z + (G.m z)⁻¹ * ∑ y : X, G.b z y * f y) := by
      ext z; change (M : ℂ) * (f z : ℂ) - G.laplacian (VertexL2.ofReal G f) z = _
      rw [laplacian_apply]; simp_rw [VertexL2.ofReal_apply]
      push_cast; simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
    refine ⟨fun z ↦ ?_, by rw [hEq]; ext z; simp⟩
    rw [hEq, VertexL2.ofReal_apply, Complex.ofReal_re]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (Finset.single_le_sum (fun w _ ↦
      mul_nonneg (inv_nonneg.mpr (G.m_nonneg w)) (Finset.sum_nonneg fun y _ ↦ G.b_nonneg w y))
        (Finset.mem_univ z))) (hf z)) (mul_nonneg (inv_nonneg.mpr (G.m_nonneg z))
          (Finset.sum_nonneg fun y _ ↦ mul_nonneg (G.b_nonneg z y) (hf y)))
  have hpow : ∀ k : ℕ, ∀ z : X, 0 ≤ ((A ^ k) (VertexL2.ofReal G ρ) z).re ∧
      VertexL2.ofReal G (fun w ↦ ((A ^ k) (VertexL2.ofReal G ρ) w).re) =
        (A ^ k) (VertexL2.ofReal G ρ) := by
    intro k; induction k with
    | zero => intro z; simpa using hρ z
    | succ k ih =>
      intro z
      have hk := hA_nonneg (fun w ↦ ((A ^ k) (VertexL2.ofReal G ρ) w).re) (fun w ↦ (ih w).1)
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ← (ih z).2]
      exact ⟨hk.1 z, hk.2⟩
  let 𝔸 := VertexL2 G →L[ℂ] VertexL2 G
  have hdecomp : (-t) • G.laplacianCLM =
      ((-t * M : ℝ) : ℂ) • (1 : 𝔸) + ((t : ℝ) : ℂ) • A := by
    ext f z; dsimp [A]
    simp only [add_apply, sub_apply, FunLike.coe_smul, Pi.smul_apply, one_apply_eq_self]
    change ((-t : ℝ) : ℂ) * G.laplacianCLM f z =
      ((-t * M : ℝ) : ℂ) * f z + (t : ℂ) * ((M : ℂ) * f z - G.laplacianCLM f z)
    push_cast; ring
  have hexp_split : G.heatSemigroup t =
      ((Real.exp (-t * M) : ℝ) : ℂ) • NormedSpace.exp (t • A) := by
    have hcomm : Commute (((-t * M : ℝ) : ℂ) • (1 : 𝔸)) (((t : ℝ) : ℂ) • A) :=
      ((Commute.one_left A).smul_left ((-t * M : ℝ) : ℂ)).smul_right ((t : ℝ) : ℂ)
    rw [heatSemigroup_def, hdecomp, NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) (𝔸 := 𝔸)
      hcomm ((NormedSpace.expSeries_radius_eq_top ℂ 𝔸).symm ▸ edist_lt_top _ _)
      ((NormedSpace.expSeries_radius_eq_top ℂ 𝔸).symm ▸ edist_lt_top _ _),
      show (((-t * M : ℝ) : ℂ) • (1 : 𝔸)) = algebraMap ℂ 𝔸 ((-t * M : ℝ) : ℂ) from
        (Algebra.algebraMap_eq_smul_one _).symm,
      ← NormedSpace.algebraMap_exp_comm ((-t * M : ℝ) : ℂ), Algebra.algebraMap_eq_smul_one,
      ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp,
      show ((t : ℝ) : ℂ) • A = t • A from by ext f z; rfl, smul_mul_assoc, one_mul]
  let ev : 𝔸 →L[ℝ] ℝ := Complex.reCLM.comp ((VertexL2.evalCLM G x).restrictScalars ℝ |>.comp
    ((ContinuousLinearMap.apply ℂ (VertexL2 G) (VertexL2.ofReal G ρ)).restrictScalars ℝ))
  have hsum : HasSum (fun k : ℕ ↦ (t ^ k / (k.factorial : ℝ)) *
      ((A ^ k) (VertexL2.ofReal G ρ) x).re) (ev (NormedSpace.exp (t • A))) := by
    refine ((hasSum_exp_real G (t • A)).map ev ev.continuous).congr_fun fun k ↦ ?_
    change (t ^ k / (k.factorial : ℝ)) * ((A ^ k) (VertexL2.ofReal G ρ) x).re =
      Complex.reCLM ((VertexL2.evalCLM G x) (((k.factorial : ℝ)⁻¹ • ((t • A) ^ k))
        (VertexL2.ofReal G ρ)))
    rw [smul_pow, smul_smul, FunLike.coe_smul, Pi.smul_apply, VertexL2.evalCLM_apply]
    change (t ^ k / (k.factorial : ℝ)) * ((A ^ k) (VertexL2.ofReal G ρ) x).re =
      ((((k.factorial : ℝ)⁻¹ * t ^ k : ℝ) • ((A ^ k) (VertexL2.ofReal G ρ)) x)).re
    rw [← Complex.coe_smul, smul_eq_mul, Complex.re_ofReal_mul, div_eq_inv_mul]
  have hle : ρ x ≤ ev (NormedSpace.exp (t • A)) := by
    simpa [ev] using sum_le_hasSum ({0} : Finset ℕ) (fun k _ ↦
      mul_nonneg (div_nonneg (pow_nonneg ht k) (Nat.cast_nonneg _)) (hpow k x).1) hsum
  rw [heatSemigroupReal_def, hexp_split, FunLike.coe_smul, Pi.smul_apply,
    VertexL2.smul_apply, Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left hle (Real.exp_pos (-t * M)).le

theorem heatSemigroupReal_nonneg (G : FiniteWeightedGraph X) {t : ℝ} (ht : 0 ≤ t)
    {ρ : X → ℝ} (hρ : ∀ x, 0 ≤ ρ x) (x : X) : 0 ≤ G.heatSemigroupReal t ρ x :=
  le_trans (mul_nonneg (Real.exp_pos _).le (hρ x)) (G.exp_neg_mul_le_heatSemigroupReal ht hρ x)

theorem heatSemigroupReal_pos (G : FiniteWeightedGraph X) {t : ℝ} (ht : 0 ≤ t)
    {ρ : X → ℝ} (hρ : ∀ x, 0 < ρ x) (x : X) : 0 < G.heatSemigroupReal t ρ x :=
  lt_of_lt_of_le (mul_pos (Real.exp_pos _) (hρ x))
    (G.exp_neg_mul_le_heatSemigroupReal ht (fun z ↦ (hρ z).le) x)

end FiniteWeightedGraph

/-! ### Tensor products, edge multiplication, and carré du champ `Γ`, `Γ₂` -/

/-- Tensor product `(f ⊗ g)(x, y) = f(x) g(y)` on `X × X`. -/
def tensorFun {X : Type*} (f g : X → ℂ) (e : X × X) : ℂ := f e.1 * g e.2
theorem tensorFun_def {X : Type*} (f g : X → ℂ) (e : X × X) :
    tensorFun f g e = f e.1 * g e.2 := rfl
@[simp, grind =] theorem tensorFun_apply {X : Type*} (f g : X → ℂ) (x y : X) :
    tensorFun f g (x, y) = f x * g y := rfl

namespace FiniteWeightedGraph
/-- Pointwise multiplication operator `(w · ξ)(x, y) = w(x, y) * ξ(x, y)` on `EdgeL2 G`. -/
def edgeMul (G : FiniteWeightedGraph X) (w : X × X → ℂ) : EdgeL2 G →ₗ[ℂ] EdgeL2 G where
  toFun ξ := ⟨fun e ↦ w e.1 * ξ e⟩
  map_add' ξ η := EdgeL2.ext fun e ↦ by simp [mul_add]
  map_smul' c ξ := EdgeL2.ext fun e ↦ by
    rw [EdgeL2.coe_mk, EdgeL2.coe_mk]; change w e.1 * (c * ξ e) = c * (w e.1 * ξ e); ring
theorem edgeMul_def (G : FiniteWeightedGraph X) (w : X × X → ℂ) (ξ : EdgeL2 G)
    (e : EdgeSupport G) : G.edgeMul w ξ e = w e.1 * ξ e := rfl
@[simp, grind =] theorem edgeMul_apply (G : FiniteWeightedGraph X) (w : X × X → ℂ) (ξ : EdgeL2 G)
    (e : EdgeSupport G) : G.edgeMul w ξ e = w e.1 * ξ e := rfl
@[simp, grind =] theorem edgeMul_eval (G : FiniteWeightedGraph X) (w : X × X → ℂ) (ξ : EdgeL2 G)
    (x y : X) : (G.edgeMul w ξ).eval x y = w (x, y) * ξ.eval x y := by
  by_cases h : 0 < G.b x y
  · rw [EdgeL2.eval_of_pos _ h, EdgeL2.eval_of_pos _ h, edgeMul_apply]
  · rw [EdgeL2.eval_of_not_pos _ h, EdgeL2.eval_of_not_pos _ h, mul_zero]
private lemma inner_edgeMul_real_eq (G : FiniteWeightedGraph X) (w : X × X → ℝ) (ξ : EdgeL2 G) :
    ⟪ξ, G.edgeMul (fun e ↦ (w e : ℂ)) ξ⟫_ℂ =
      (((1 / 2 : ℝ) * ∑ x : X, ∑ y : X, G.b x y * w (x, y) * ‖ξ.eval x y‖ ^ 2 : ℝ) : ℂ) := by
  rw [EdgeL2.inner_eq]; push_cast; congr 1
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [edgeMul_eval, mul_left_comm (star (ξ.eval x y)),
    show star (ξ.eval x y) * ξ.eval x y = (‖ξ.eval x y‖ ^ 2 : ℂ) from Complex.conj_mul' _]; ring
theorem inner_edgeMul_real_im (G : FiniteWeightedGraph X) (w : X × X → ℝ) (ξ : EdgeL2 G) :
    (⟪ξ, G.edgeMul (fun e ↦ (w e : ℂ)) ξ⟫_ℂ).im = 0 := by
  rw [G.inner_edgeMul_real_eq w ξ, Complex.ofReal_im]
theorem inner_edgeMul_real_re (G : FiniteWeightedGraph X) (w : X × X → ℝ) (ξ : EdgeL2 G) :
    (⟪ξ, G.edgeMul (fun e ↦ (w e : ℂ)) ξ⟫_ℂ).re =
      (1 / 2 : ℝ) * ∑ x : X, ∑ y : X, G.b x y * w (x, y) * ‖ξ.eval x y‖ ^ 2 := by
  rw [G.inner_edgeMul_real_eq w ξ, Complex.ofReal_re]
theorem ofReal_inner_edgeMul_real (G : FiniteWeightedGraph X) (w : X × X → ℝ) (ξ : EdgeL2 G) :
    ((⟪ξ, G.edgeMul (fun e ↦ (w e : ℂ)) ξ⟫_ℂ).re : ℂ) =
      ⟪ξ, G.edgeMul (fun e ↦ (w e : ℂ)) ξ⟫_ℂ := by
  rw [G.inner_edgeMul_real_eq w ξ, Complex.ofReal_re]
/-- The bilinear carré du champ operator `Γ(f, g) = (1/2) (star(Lf) g + star(f) Lg - L(star(f) g))`.
-/
noncomputable def carreDuChamp (G : FiniteWeightedGraph X) (f g : X → ℂ) (x : X) : ℂ :=
  (1 / 2 : ℂ) * (star (G.laplacian (VertexL2.ofFun G f) x) * g x +
    star (f x) * G.laplacian (VertexL2.ofFun G g) x -
    G.laplacian (VertexL2.ofFun G (fun y ↦ star (f y) * g y)) x)
theorem carreDuChamp_def (G : FiniteWeightedGraph X) (f g : X → ℂ) (x : X) :
    G.carreDuChamp f g x = (1 / 2 : ℂ) * (star (G.laplacian (VertexL2.ofFun G f) x) * g x +
      star (f x) * G.laplacian (VertexL2.ofFun G g) x -
      G.laplacian (VertexL2.ofFun G (fun y ↦ star (f y) * g y)) x) := rfl
theorem carreDuChamp_eq (G : FiniteWeightedGraph X) (f g : X → ℂ) (x : X) :
    G.carreDuChamp f g x =
      (2 * G.m x : ℂ)⁻¹ * ∑ y : X, (G.b x y : ℂ) * star (f x - f y) * (g x - g y) := by
  rw [carreDuChamp_def, laplacian_apply, laplacian_apply, laplacian_apply]
  simp only [VertexL2.ofFun_apply, Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal,
    map_sum, map_sub]
  rw [mul_assoc ((G.m x : ℂ)⁻¹), mul_left_comm (starRingEnd ℂ (f x)) ((G.m x : ℂ)⁻¹),
    ← mul_add, ← mul_sub, ← mul_assoc, show (1 / 2 : ℂ) * (G.m x : ℂ)⁻¹ = (2 * G.m x : ℂ)⁻¹ by
      ring, show (∑ y : X, (G.b x y : ℂ) * (starRingEnd ℂ (f x) - starRingEnd ℂ (f y))) * g x +
        starRingEnd ℂ (f x) * (∑ y : X, (G.b x y : ℂ) * (g x - g y)) -
        ∑ y : X, (G.b x y : ℂ) * (starRingEnd ℂ (f x) * g x - starRingEnd ℂ (f y) * g y) =
      ∑ y : X, (G.b x y : ℂ) * (starRingEnd ℂ (f x) - starRingEnd ℂ (f y)) * (g x - g y) by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by ring]
theorem carreDuChamp_re_eq (G : FiniteWeightedGraph X) (f g : X → ℂ) (x : X) :
    (G.carreDuChamp f g x).re =
      (2 * G.m x)⁻¹ * ∑ y : X, G.b x y * (star (f x - f y) * (g x - g y)).re := by
  rw [carreDuChamp_eq, show (2 * G.m x : ℂ)⁻¹ = (((2 * G.m x : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, Complex.re_sum]
  congr 1; exact Finset.sum_congr rfl fun y _ ↦ by rw [mul_assoc, Complex.re_ofReal_mul]
/-- Diagonal real-valued carré du champ `Γ(f)(x) = (1 / (2 m(x))) ∑ y, b(x, y) ‖f(x) - f(y)‖²`.
-/
noncomputable def carreDuChampDiag (G : FiniteWeightedGraph X) (f : X → ℂ) (x : X) : ℝ :=
  (2 * G.m x)⁻¹ * ∑ y : X, G.b x y * ‖f x - f y‖ ^ 2
theorem carreDuChampDiag_def (G : FiniteWeightedGraph X) (f : X → ℂ) (x : X) :
    G.carreDuChampDiag f x = (2 * G.m x)⁻¹ * ∑ y : X, G.b x y * ‖f x - f y‖ ^ 2 := rfl
theorem carreDuChampDiag_nonneg (G : FiniteWeightedGraph X) (f : X → ℂ) (x : X) :
    0 ≤ G.carreDuChampDiag f x :=
  mul_nonneg (inv_nonneg.mpr (mul_nonneg zero_le_two (G.m_nonneg x)))
    (Finset.sum_nonneg fun y _ ↦ mul_nonneg (G.b_nonneg x y) (sq_nonneg _))
@[simp, grind =] theorem ofReal_carreDuChampDiag (G : FiniteWeightedGraph X) (f : X → ℂ) (x : X) :
    (G.carreDuChampDiag f x : ℂ) = G.carreDuChamp f f x := by
  rw [carreDuChampDiag_def, carreDuChamp_eq]; push_cast; congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [mul_assoc, show (‖f x - f y‖ ^ 2 : ℂ) = star (f x - f y) * (f x - f y) from
    (Complex.conj_mul' _).symm]
theorem carreDuChampDiag_star (G : FiniteWeightedGraph X) (f : X → ℂ) :
    G.carreDuChampDiag (fun x ↦ star (f x)) = G.carreDuChampDiag f := by
  ext x; simp only [carreDuChampDiag_def]; congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [← star_sub, norm_star]
/-- The iterated carré du champ operator `Γ₂(f) = (1/2) (Γ(L f, f) + Γ(f, L f) - L Γ(f))`. -/
noncomputable def carreDuChamp₂ (G : FiniteWeightedGraph X) (f : X → ℂ) (x : X) : ℝ :=
  ((1 / 2 : ℂ) * (G.carreDuChamp (G.laplacian (VertexL2.ofFun G f)) f x +
    G.carreDuChamp f (G.laplacian (VertexL2.ofFun G f)) x -
    G.laplacian (VertexL2.ofReal G (G.carreDuChampDiag f)) x)).re
theorem carreDuChamp₂_def (G : FiniteWeightedGraph X) (f : X → ℂ) (x : X) :
    G.carreDuChamp₂ f x = ((1 / 2 : ℂ) * (G.carreDuChamp (G.laplacian (VertexL2.ofFun G f)) f x +
      G.carreDuChamp f (G.laplacian (VertexL2.ofFun G f)) x -
      G.laplacian (VertexL2.ofReal G (G.carreDuChampDiag f)) x)).re := rfl
theorem carreDuChamp₂_eq (G : FiniteWeightedGraph X) (f : X → ℂ) (x : X) :
    G.carreDuChamp₂ f x = (G.carreDuChamp f (G.laplacian (VertexL2.ofFun G f)) x).re -
        (1 / 2 : ℝ) * G.laplacianReal (G.carreDuChampDiag f) x := by
  have hconj : G.carreDuChamp (G.laplacian (VertexL2.ofFun G f)) f x =
      star (G.carreDuChamp f (G.laplacian (VertexL2.ofFun G f)) x) := by
    rw [carreDuChamp_eq, carreDuChamp_eq, Complex.star_def, map_mul, map_inv₀, map_mul,
      map_ofNat, Complex.conj_ofReal, map_sum]; congr 1; refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [map_mul, map_sub, Complex.conj_ofReal, Complex.conj_conj]; ring
  rw [carreDuChamp₂_def, hconj, ← G.ofReal_laplacianReal,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, Complex.sub_re,
    Complex.add_re, Complex.star_def, Complex.conj_re, VertexL2.ofReal_apply, Complex.ofReal_re]
  ring
end FiniteWeightedGraph

end GraphBasics

end WeightedGraphCurvature

end Papers.arxiv_2401_05179
