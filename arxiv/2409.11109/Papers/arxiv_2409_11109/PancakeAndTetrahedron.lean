module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iñaki Garay, Etera R. Livine, "Geometric
   Formula for 2d Ising Zeros: Examples & Numerics", arXiv:2409.11109v4,
   https://arxiv.org/abs/2409.11109v4, DOI: https://doi.org/10.1016/j.geomphys.2024.105406.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_11109.CirclePattern
public import Papers.arxiv_2409_11109.KramersWannier
public import Papers.arxiv_2409_11109.LoopPolynomial
public import TauCeti.Combinatorics.Graph.Simple

import Mathlib.Geometry.Euclidean.Triangle

/-!
# Theta-Graph Triangular Pancake and Tetrahedral Ising Zeros

Formalizes Section I.B (*Examples: Triangle and Tetrahedron*, `IsingCheck-arxiv-vf.tex` lines
718–1036) of Iñaki Garay and Etera R. Livine, *Geometric Formula for 2d Ising Zeros: Examples &
Numerics* (`arXiv:2409.11109v4`), on canonical `Graph` and `EuclideanSpace ℝ (Fin 3)` carriers:
- $\Theta$ multigraph and 3D triangular pancake zeros (`thetaGraph`, `thetaLoopPoly`,
  `pancakeEdgeCoupling`, `loopPolynomial_thetaGraph_pancakeEdgeCoupling_eq_zero`), Eqs. (9)–(11);
- $\mathcal{T} = T^*$, $T$, $K_4$/dual `Graph.Iso`s, quartic factorization, and 3D regular
  tetrahedron zeros (`tetrahedralGraph`, `regTetVertex`, `regTetEdgeCoupling_eq`), Eqs. (12)–(15);
- Kramers–Wannier duality and root exchange (`loopPolynomial_tetrahedralGraph_kramersWannier`,
  `kramersWannier_equilateralTetrahedronCoupling`), Eqs. (21)–(23).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_11109

open Finset Function Set Graph
open scoped EuclideanGeometry InnerProductSpace Matrix

private lemma sum_univ_equiv {α β : Type*} {ft : Fintype α} [Fintype β] (e : α ≃ β)
    (f : α → ℂ) (g : β → ℂ) (h : ∀ x, f x = g (e x)) :
    ∑ x ∈ @Finset.univ α ft, f x = ∑ y, g y := by
  have : Fintype α := ft
  rw [Subsingleton.elim ft this]
  exact Fintype.sum_equiv e f g h

/-! ### 1. The $\Theta$ multigraph and three-dimensional triangular pancake -/

/-- The trivalent $\Theta$ multigraph on two Boolean vertices with three parallel links. -/
def thetaGraph : Graph Bool (Fin 3) := Graph.banana false true Set.univ
/-- Definitional unfolding of `thetaGraph`. -/
theorem thetaGraph_def : thetaGraph = Graph.banana false true Set.univ := by rfl
@[simp, grind =] theorem vertexSet_thetaGraph : V(thetaGraph) = Set.univ := by
  ext b; cases b <;> simp [thetaGraph_def]
@[simp, grind =] theorem edgeSet_thetaGraph : E(thetaGraph) = Set.univ := by rfl
@[simp, grind =] theorem thetaGraph_isLink (e : Fin 3) (x y : Bool) :
    thetaGraph.IsLink e x y ↔ (x = false ∧ y = true) ∨ (x = true ∧ y = false) := by
  simp [thetaGraph_def]

instance instFintypeVertexSetThetaGraph : Fintype V(thetaGraph) :=
  Fintype.ofEquiv Bool ⟨fun b ↦ ⟨b, vertexSet_thetaGraph ▸ mem_univ b⟩, Subtype.val,
    fun _ ↦ rfl, fun _ ↦ rfl⟩
instance instFintypeEdgeSetThetaGraph : Fintype E(thetaGraph) :=
  Fintype.ofEquiv (Fin 3) ⟨fun e ↦ ⟨e, edgeSet_thetaGraph ▸ mem_univ e⟩, Subtype.val,
    fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- `thetaGraph` is loopless. -/
theorem thetaGraph_loopless : thetaGraph.Loopless where not_isLoopAt _ _ := by simp [thetaGraph_def]
local instance instLooplessThetaGraph : thetaGraph.Loopless := thetaGraph_loopless
/-- `thetaGraph` is $3$-regular (trivalent). -/
theorem thetaGraph_isRegularOfDegree_three : thetaGraph.IsRegularOfDegree 3 := by
  rw [Graph.isRegularOfDegree_def]; intro x _
  have hinc : thetaGraph.incidenceSet x = Set.univ := by ext e; cases x <;> simp [thetaGraph_def]
  rw [hinc, Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]

/-- Loop polynomial $P_\Theta(Y_1, Y_2, Y_3) = 1 + Y_1 Y_2 + Y_2 Y_3 + Y_3 Y_1$ (Eq. (9)). -/
def thetaLoopPoly (Y₁ Y₂ Y₃ : ℂ) : ℂ := 1 + Y₁ * Y₂ + Y₂ * Y₃ + Y₃ * Y₁
/-- Definitional unfolding of `thetaLoopPoly`. -/
theorem thetaLoopPoly_def (Y₁ Y₂ Y₃ : ℂ) :
    thetaLoopPoly Y₁ Y₂ Y₃ = 1 + Y₁ * Y₂ + Y₂ * Y₃ + Y₃ * Y₁ := by rfl

private def spinC (b : Bool) : ℂ := cond b 1 (-1)
private lemma ofReal_isingSpin_eq_spinC (b : Bool) :
    (ProbabilityTheory.isingSpin b : ℂ) = spinC b := by cases b <;> simp [spinC]

/-- Evaluation of `loopPolynomial thetaGraph` as `thetaLoopPoly` (Eq. (9)). -/
theorem loopPolynomial_thetaGraph (Y : Fin 3 → ℂ) :
    loopPolynomial thetaGraph (fun e ↦ Y e.1) = thetaLoopPoly (Y 0) (Y 1) (Y 2) := by
  rw [loopPolynomial_eq_inv_two_pow_sum_univ thetaGraph vertexSet_thetaGraph edgeSet_thetaGraph
    (fun _ ↦ false) (fun _ ↦ true) (fun _ ↦ by simp) Y]
  simp_rw [ofReal_isingSpin_eq_spinC]
  let ev : (Bool → Bool) ≃ Bool × Bool :=
    ⟨fun σ ↦ (σ false, σ true), fun p b ↦ cond b p.2 p.1,
      fun σ ↦ by ext b; cases b <;> rfl, fun ⟨_, _⟩ ↦ rfl⟩
  refine Eq.trans (congrArg _ (sum_univ_equiv ev _
    (fun p : Bool × Bool ↦ ∏ e : Fin 3, (1 + Y e * (spinC p.1 * spinC p.2))) fun σ ↦ ?_)) ?_
  · have h1 : σ false = (ev σ).1 := rfl; have h2 : σ true = (ev σ).2 := rfl; simp_rw [h1, h2]
  · rw [Fintype.sum_prod_type]
    simp only [Fintype.card_bool, Fintype.sum_bool, Fin.prod_univ_three, spinC, Bool.cond_true,
      Bool.cond_false, thetaLoopPoly_def]; ring

/-- Planar pancake geometric coupling ansatz $Y^{(0)}(\varphi) = i \tan(\varphi / 2)$ (Eq. (10)). -/
noncomputable def pancakeAngleCoupling (φ : ℝ) : ℂ := Complex.I * (Real.tan (φ / 2) : ℂ)
/-- Definitional unfolding of `pancakeAngleCoupling`. -/
theorem pancakeAngleCoupling_def (φ : ℝ) :
    pancakeAngleCoupling φ = Complex.I * (Real.tan (φ / 2) : ℂ) := by rfl
private lemma pancakeAngleCoupling_re (φ : ℝ) : (pancakeAngleCoupling φ).re = 0 := by
  rw [pancakeAngleCoupling_def, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]; ring

/-- Relation between `geometricCoupling π φ φ` and `pancakeAngleCoupling φ`. -/
theorem geometricCoupling_pi_self {φ : ℝ} (h : 0 ≤ Real.tan (φ / 2)) :
    geometricCoupling Real.pi φ φ = pancakeAngleCoupling φ := by
  rw [geometricCoupling_def, pancakeAngleCoupling_def, Real.sqrt_mul_self h,
    mul_comm Complex.I, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]

/-- Equivalence between $P_\Theta(Y^{(0)}) = 0$ and the half-tangent identity (Eq. (11)). -/
theorem thetaLoopPoly_pancakeAngleCoupling_eq_zero_iff (φ₁ φ₂ φ₃ : ℝ) :
    thetaLoopPoly (pancakeAngleCoupling φ₁) (pancakeAngleCoupling φ₂)
        (pancakeAngleCoupling φ₃) = 0 ↔
      Real.tan (φ₁ / 2) * Real.tan (φ₂ / 2) + Real.tan (φ₂ / 2) * Real.tan (φ₃ / 2) +
        Real.tan (φ₃ / 2) * Real.tan (φ₁ / 2) = 1 := by
  rw [thetaLoopPoly_def, pancakeAngleCoupling_def, pancakeAngleCoupling_def,
    pancakeAngleCoupling_def]
  generalize Real.tan (φ₁ / 2) = t₁, Real.tan (φ₂ / 2) = t₂, Real.tan (φ₃ / 2) = t₃
  have heval : 1 + Complex.I * ↑t₁ * (Complex.I * ↑t₂) + Complex.I * ↑t₂ * (Complex.I * ↑t₃) +
      Complex.I * ↑t₃ * (Complex.I * ↑t₁) = ((1 - (t₁ * t₂ + t₂ * t₃ + t₃ * t₁) : ℝ) : ℂ) := by
    push_cast; rw [show 1 + Complex.I * ↑t₁ * (Complex.I * ↑t₂) +
      Complex.I * ↑t₂ * (Complex.I * ↑t₃) + Complex.I * ↑t₃ * (Complex.I * ↑t₁) =
      1 + Complex.I ^ 2 * (↑t₁ * ↑t₂ + ↑t₂ * ↑t₃ + ↑t₃ * ↑t₁) by ring, Complex.I_sq]; ring
  rw [heval, Complex.ofReal_eq_zero, sub_eq_zero, eq_comm]

/-- Vanishing of `thetaLoopPoly` on `pancakeAngleCoupling` when $\sum \varphi_k = \pi$. -/
theorem thetaLoopPoly_pancakeAngleCoupling_eq_zero_of_add_eq_pi {φ₁ φ₂ φ₃ : ℝ}
    (hsum : φ₁ + φ₂ + φ₃ = Real.pi) (hc₁ : Real.cos (φ₁ / 2) ≠ 0)
    (hc₂ : Real.cos (φ₂ / 2) ≠ 0) (hc₃ : Real.cos (φ₃ / 2) ≠ 0) :
    thetaLoopPoly (pancakeAngleCoupling φ₁) (pancakeAngleCoupling φ₂)
      (pancakeAngleCoupling φ₃) = 0 :=
  (thetaLoopPoly_pancakeAngleCoupling_eq_zero_iff φ₁ φ₂ φ₃).mpr
    (sum_tan_half_mul_eq_one hsum hc₁ hc₂ hc₃)

/-- Three-dimensional `edgeGeometricCoupling`s across edges `BC`, `CA`, `AB` of a pancake. -/
noncomputable def pancakeEdgeCoupling (A B C : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℂ
  | 0 => edgeGeometricCoupling B C A A | 1 => edgeGeometricCoupling C A B B
  | 2 => edgeGeometricCoupling A B C C
/-- Matrix characterization of `pancakeEdgeCoupling`. -/
theorem pancakeEdgeCoupling_def (A B C : EuclideanSpace ℝ (Fin 3)) :
    pancakeEdgeCoupling A B C = ![edgeGeometricCoupling B C A A, edgeGeometricCoupling C A B B,
      edgeGeometricCoupling A B C C] := by ext i; fin_cases i <;> rfl
@[simp, grind =] theorem pancakeEdgeCoupling_zero (A B C : EuclideanSpace ℝ (Fin 3)) :
    pancakeEdgeCoupling A B C 0 = edgeGeometricCoupling B C A A := by rfl
@[simp, grind =] theorem pancakeEdgeCoupling_one (A B C : EuclideanSpace ℝ (Fin 3)) :
    pancakeEdgeCoupling A B C 1 = edgeGeometricCoupling C A B B := by rfl
@[simp, grind =] theorem pancakeEdgeCoupling_two (A B C : EuclideanSpace ℝ (Fin 3)) :
    pancakeEdgeCoupling A B C 2 = edgeGeometricCoupling A B C C := by rfl
private lemma not_collinear_bca {A B C : EuclideanSpace ℝ (Fin 3)}
    (h : ¬Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 3)))) :
    ¬Collinear ℝ ({B, C, A} : Set (EuclideanSpace ℝ (Fin 3))) := by
  convert h using 2; ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto

/-- All three shared edges of a non-collinear 3D triangular pancake have signed dihedral $\pi$. -/
theorem signedDihedralAngle_pancake_edges {A B C : EuclideanSpace ℝ (Fin 3)}
    (hABC : ¬Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 3)))) :
    signedDihedralAngle B C A A = Real.pi ∧ signedDihedralAngle C A B B = Real.pi ∧
      signedDihedralAngle A B C C = Real.pi :=
  ⟨signedDihedralAngle_pancake (triangleNormal_ne_zero_iff.mpr (not_collinear_bca hABC)),
    signedDihedralAngle_pancake
      (triangleNormal_ne_zero_iff.mpr (not_collinear_bca (not_collinear_bca hABC))),
    signedDihedralAngle_pancake (triangleNormal_ne_zero_iff.mpr hABC)⟩
/-- Each `pancakeEdgeCoupling` of a non-collinear 3D triangle equals `pancakeAngleCoupling`. -/
theorem pancakeEdgeCoupling_eq_pancakeAngleCoupling {A B C : EuclideanSpace ℝ (Fin 3)}
    (hABC : ¬Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 3)))) :
    pancakeEdgeCoupling A B C 0 = pancakeAngleCoupling (∠ C A B) ∧
      pancakeEdgeCoupling A B C 1 = pancakeAngleCoupling (∠ A B C) ∧
      pancakeEdgeCoupling A B C 2 = pancakeAngleCoupling (∠ B C A) :=
  ⟨by rw [pancakeEdgeCoupling_zero, edgeGeometricCoupling_pancake (not_collinear_bca hABC),
      EuclideanGeometry.angle_comm B A C, pancakeAngleCoupling_def],
   by rw [pancakeEdgeCoupling_one,
      edgeGeometricCoupling_pancake (not_collinear_bca (not_collinear_bca hABC)),
      EuclideanGeometry.angle_comm C B A, pancakeAngleCoupling_def],
   by rw [pancakeEdgeCoupling_two, edgeGeometricCoupling_pancake hABC,
      EuclideanGeometry.angle_comm A C B, pancakeAngleCoupling_def]⟩
/-- Genuine 3D triangular pancake zero theorem on `loopPolynomial thetaGraph`. -/
theorem loopPolynomial_thetaGraph_pancakeEdgeCoupling_eq_zero {A B C : EuclideanSpace ℝ (Fin 3)}
    (hABC : ¬Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 3)))) :
    loopPolynomial thetaGraph (fun e ↦ pancakeEdgeCoupling A B C e.1) = 0 := by
  obtain ⟨h0, h1, h2⟩ := pancakeEdgeCoupling_eq_pancakeAngleCoupling hABC
  rw [loopPolynomial_thetaGraph, h0, h1, h2, thetaLoopPoly_pancakeAngleCoupling_eq_zero_iff]
  exact sum_tan_half_triangle_angles_eq_one hABC
/-- Away from $\cosh(y_e) = 0$, couplings realizing `pancakeEdgeCoupling` annihilate $Z_\Theta$. -/
theorem isingPartition_thetaGraph_eq_zero_of_pancakeEdgeCoupling
    {A B C : EuclideanSpace ℝ (Fin 3)}
    (hABC : ¬Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 3))))
    {y : E(thetaGraph) → ℂ} (hc : ∀ e, Complex.cosh (y e) ≠ 0)
    (hy : ∀ e, Complex.tanh (y e) = pancakeEdgeCoupling A B C e.1) :
    isingPartition thetaGraph y = 0 := by
  rw [isingPartition_eq_zero_iff_loopPolynomial_eq_zero thetaGraph y hc, funext hy]
  exact loopPolynomial_thetaGraph_pancakeEdgeCoupling_eq_zero hABC

/-- Concrete 3D non-vacuity benchmark on `(vec3 0 0 0, vec3 1 0 0, vec3 0 1 0)`. -/
theorem pancake_right_triangle_benchmark :
    ¬Collinear ℝ ({vec3 0 0 0, vec3 1 0 0, vec3 0 1 0} : Set (EuclideanSpace ℝ (Fin 3))) ∧
      loopPolynomial thetaGraph
        (fun e ↦ pancakeEdgeCoupling (vec3 0 0 0) (vec3 1 0 0) (vec3 0 1 0) e.1) = 0 ∧
      ∃ y : E(thetaGraph) → ℂ, (∀ e, Complex.cosh (y e) ≠ 0) ∧
        (∀ e, Complex.tanh (y e) =
          pancakeEdgeCoupling (vec3 0 0 0) (vec3 1 0 0) (vec3 0 1 0) e.1) ∧
        isingPartition thetaGraph y = 0 := by
  let P₀ := vec3 0 0 0; let P₁ := vec3 1 0 0; let P₂ := vec3 0 1 0
  have hABC : ¬Collinear ℝ ({P₀, P₁, P₂} : Set _) :=
    triangleNormal_ne_zero_iff.mp (by rw [triangleNormal_vec3, ne_eq, vec3_eq_zero_iff]; norm_num)
  obtain ⟨h0, h1, h2⟩ := pancakeEdgeCoupling_eq_pancakeAngleCoupling hABC
  have hre : ∀ i : Fin 3, (pancakeEdgeCoupling P₀ P₁ P₂ i).re = 0
    | 0 => h0 ▸ pancakeAngleCoupling_re _ | 1 => h1 ▸ pancakeAngleCoupling_re _
    | 2 => h2 ▸ pancakeAngleCoupling_re _
  have hex (i : Fin 3) := exists_cosh_ne_zero_and_tanh_eq (w := pancakeEdgeCoupling P₀ P₁ P₂ i)
    (fun hEq ↦ by have := hre i; rw [hEq] at this; norm_num at this)
    (fun hEq ↦ by have := hre i; rw [hEq] at this; norm_num at this)
  choose y₀ hy₀_cosh hy₀_tanh using hex
  exact ⟨hABC, loopPolynomial_thetaGraph_pancakeEdgeCoupling_eq_zero hABC, fun e ↦ y₀ e.1,
    fun e ↦ hy₀_cosh e.1, fun e ↦ hy₀_tanh e.1,
    isingPartition_thetaGraph_eq_zero_of_pancakeEdgeCoupling hABC
      (fun e ↦ hy₀_cosh e.1) (fun e ↦ hy₀_tanh e.1)⟩

/-! ### 2. Tetrahedral graph $\mathcal{T} = T^*$, dual tetrahedron $T$, and graph isomorphisms -/

/-- Endpoint pairs in `Fin 4` (`0=a, 1=b, 2=c, 3=d`) for links $Y_1,\dots,Y_6$ of $\mathcal{T}$. -/
def tetrahedralEdgeEnds : Fin 6 → Sym2 (Fin 4)
  | 0 => s(2, 3) | 1 => s(1, 3) | 2 => s(0, 3) | 3 => s(0, 1) | 4 => s(0, 2) | 5 => s(1, 2)
/-- Matrix characterization of `tetrahedralEdgeEnds`. -/
theorem tetrahedralEdgeEnds_def :
    tetrahedralEdgeEnds = ![s(2, 3), s(1, 3), s(0, 3), s(0, 1), s(0, 2), s(1, 2)] := by
  ext i; fin_cases i <;> rfl

/-- Endpoint pairs in `Fin 4` for the six dual edges $Y_1,\dots,Y_6$ of $T$ (Fig. 7b & Eq. (21)). -/
def dualTetrahedronEdgeEnds : Fin 6 → Sym2 (Fin 4)
  | 0 => s(0, 1) | 1 => s(0, 2) | 2 => s(1, 2) | 3 => s(2, 3) | 4 => s(1, 3) | 5 => s(0, 3)
/-- Matrix characterization of `dualTetrahedronEdgeEnds`. -/
theorem dualTetrahedronEdgeEnds_def :
    dualTetrahedronEdgeEnds = ![s(0, 1), s(0, 2), s(1, 2), s(2, 3), s(1, 3), s(0, 3)] := by
  ext i; fin_cases i <;> rfl

private def graphOfSym2 {V E : Type*} (ends : E → Sym2 V) : Graph V E where
  vertexSet := Set.univ; edgeSet := Set.univ; IsLink e x y := ends e = s(x, y)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.trans Sym2.eq_swap⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := by
    rcases Sym2.eq_iff.mp (h1.symm.trans h2) with ⟨rfl, _⟩ | ⟨rfl, _⟩
    exacts [Or.inl rfl, Or.inr rfl]
  edge_mem_iff_exists_isLink e := by
    simp only [Set.mem_univ, true_iff]; induction ends e with | h x y => exact ⟨x, y, rfl⟩
private lemma inc_graphOfSym2_iff {V E : Type*} (ends : E → Sym2 V) (x : V) (e : E) :
    (graphOfSym2 ends).Inc e x ↔ x ∈ ends e := by
  rw [Graph.Inc]; change (∃ y, ends e = s(x, y)) ↔ x ∈ ends e
  induction ends e with | h u v =>
  simp only [Sym2.mem_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
  exact ⟨by rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp,
    by rintro (rfl | rfl); exacts [⟨v, Or.inl ⟨rfl, rfl⟩⟩, ⟨u, Or.inr ⟨rfl, rfl⟩⟩]⟩
private lemma graphOfSym2_simple {V E : Type*} (ends : E → Sym2 V)
    (hnodiag : ∀ e x, ends e ≠ s(x, x)) (hinj : Function.Injective ends) :
    (graphOfSym2 ends).Simple where
  not_isLoopAt e x := by rw [← Graph.isLink_self_iff]; exact hnodiag e x
  eq_of_isLink _ _ _ _ he hf := hinj (Eq.trans he (Eq.symm hf))
private lemma graphOfSym2_isRegularOfDegree_three (ends : Fin 6 → Sym2 (Fin 4))
    (S : Fin 4 → Finset (Fin 6)) (hcard : ∀ x, (S x).card = 3)
    (hmem : ∀ x e, x ∈ ends e ↔ e ∈ S x) : (graphOfSym2 ends).IsRegularOfDegree 3 := by
  rw [Graph.isRegularOfDegree_def]; intro x _
  have heq : (graphOfSym2 ends).incidenceSet x = (S x : Set (Fin 6)) := by
    ext e; rw [Graph.mem_incidenceSet, inc_graphOfSym2_iff, mem_coe, hmem]
  rw [heq, Set.encard_coe_eq_coe_finsetCard, hcard x]

/-- The tetrahedral graph $\mathcal{T} = T^*$ on `Fin 4` and `Fin 6`. -/
def tetrahedralGraph : Graph (Fin 4) (Fin 6) := graphOfSym2 tetrahedralEdgeEnds
@[simp, grind =] theorem vertexSet_tetrahedralGraph : V(tetrahedralGraph) = Set.univ := by rfl
@[simp, grind =] theorem edgeSet_tetrahedralGraph : E(tetrahedralGraph) = Set.univ := by rfl
@[simp, grind =] theorem tetrahedralGraph_isLink (e : Fin 6) (x y : Fin 4) :
    tetrahedralGraph.IsLink e x y ↔ tetrahedralEdgeEnds e = s(x, y) := by rfl
/-- The dual tetrahedron graph $T$ on `Fin 4` and `Fin 6`. -/
def dualTetrahedronGraph : Graph (Fin 4) (Fin 6) := graphOfSym2 dualTetrahedronEdgeEnds
@[simp, grind =]
theorem vertexSet_dualTetrahedronGraph : V(dualTetrahedronGraph) = Set.univ := by rfl
@[simp, grind =]
theorem edgeSet_dualTetrahedronGraph : E(dualTetrahedronGraph) = Set.univ := by rfl
@[simp, grind =] theorem dualTetrahedronGraph_isLink (e : Fin 6) (x y : Fin 4) :
    dualTetrahedronGraph.IsLink e x y ↔ dualTetrahedronEdgeEnds e = s(x, y) := by rfl
instance instFintypeVertexSetTetrahedralGraph : Fintype V(tetrahedralGraph) :=
  Fintype.ofEquiv (Fin 4) ⟨fun x ↦ ⟨x, vertexSet_tetrahedralGraph ▸ mem_univ x⟩, Subtype.val,
    fun _ ↦ rfl, fun _ ↦ rfl⟩
instance instFintypeEdgeSetTetrahedralGraph : Fintype E(tetrahedralGraph) :=
  Fintype.ofEquiv (Fin 6) ⟨fun e ↦ ⟨e, edgeSet_tetrahedralGraph ▸ mem_univ e⟩, Subtype.val,
    fun _ ↦ rfl, fun _ ↦ rfl⟩
instance instFintypeVertexSetDualTetrahedronGraph : Fintype V(dualTetrahedronGraph) :=
  Fintype.ofEquiv (Fin 4) ⟨fun x ↦ ⟨x, vertexSet_dualTetrahedronGraph ▸ mem_univ x⟩, Subtype.val,
    fun _ ↦ rfl, fun _ ↦ rfl⟩
instance instFintypeEdgeSetDualTetrahedronGraph : Fintype E(dualTetrahedronGraph) :=
  Fintype.ofEquiv (Fin 6) ⟨fun e ↦ ⟨e, edgeSet_dualTetrahedronGraph ▸ mem_univ e⟩, Subtype.val,
    fun _ ↦ rfl, fun _ ↦ rfl⟩
private lemma tetrahedralEdgeEnds_injective : Function.Injective tetrahedralEdgeEnds := by
  decide

/-- `tetrahedralGraph` is simple. -/
theorem tetrahedralGraph_simple : tetrahedralGraph.Simple :=
  graphOfSym2_simple _ (by decide) tetrahedralEdgeEnds_injective

/-- `tetrahedralGraph` is loopless. -/
theorem tetrahedralGraph_loopless : tetrahedralGraph.Loopless := tetrahedralGraph_simple.toLoopless
local instance instSimpleTetrahedralGraph : tetrahedralGraph.Simple := tetrahedralGraph_simple
local instance instLooplessTetrahedralGraph : tetrahedralGraph.Loopless := tetrahedralGraph_loopless

/-- `dualTetrahedronGraph` is simple. -/
theorem dualTetrahedronGraph_simple : dualTetrahedronGraph.Simple :=
  graphOfSym2_simple _ (by decide) (by decide)

/-- `dualTetrahedronGraph` is loopless. -/
theorem dualTetrahedronGraph_loopless : dualTetrahedronGraph.Loopless :=
  dualTetrahedronGraph_simple.toLoopless
local instance instSimpleDualTetrahedronGraph : dualTetrahedronGraph.Simple :=
  dualTetrahedronGraph_simple
local instance instLooplessDualTetrahedronGraph : dualTetrahedronGraph.Loopless :=
  dualTetrahedronGraph_loopless

/-- `tetrahedralGraph` is $3$-regular (cubic). -/
theorem tetrahedralGraph_isRegularOfDegree_three : tetrahedralGraph.IsRegularOfDegree 3 :=
  graphOfSym2_isRegularOfDegree_three _ ![{2, 3, 4}, {1, 3, 5}, {0, 4, 5}, {0, 1, 2}]
    (by decide) (by decide)

/-- `dualTetrahedronGraph` is $3$-regular (cubic). -/
theorem dualTetrahedronGraph_isRegularOfDegree_three : dualTetrahedronGraph.IsRegularOfDegree 3 :=
  graphOfSym2_isRegularOfDegree_three _ ![{0, 1, 5}, {0, 2, 4}, {1, 2, 3}, {3, 4, 5}]
    (by decide) (by decide)

/-- Opposite-edge involution `(0, 1, 2) ↔ (3, 4, 5)` on `Fin 6`. -/
def tetDualEdgeSwap : Fin 6 ≃ Fin 6 where
  toFun | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | 5 => 2
  invFun | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | 5 => 2
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl
@[simp, grind =] theorem tetDualEdgeSwap_self (i : Fin 6) :
    tetDualEdgeSwap (tetDualEdgeSwap i) = i := by fin_cases i <;> rfl

/-- Explicit `Graph.Iso` between `tetrahedralGraph` and `dualTetrahedronGraph`. -/
def tetrahedralDualIso : tetrahedralGraph.Iso dualTetrahedronGraph where
  vertexEquiv := ⟨fun x ↦ ⟨x.1, trivial⟩, fun x ↦ ⟨x.1, trivial⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  edgeEquiv := ⟨fun e ↦ ⟨tetDualEdgeSwap e.1, trivial⟩,
    fun e ↦ ⟨tetDualEdgeSwap.symm e.1, trivial⟩,
    fun e ↦ Subtype.ext (tetDualEdgeSwap.symm_apply_apply e.1),
    fun e ↦ Subtype.ext (tetDualEdgeSwap.apply_symm_apply e.1)⟩
  map_isLink_iff e x y := by
    change dualTetrahedronEdgeEnds (tetDualEdgeSwap e.1) = s(x.1, y.1) ↔
      tetrahedralEdgeEnds e.1 = s(x.1, y.1)
    rcases e with ⟨i, _⟩; fin_cases i <;> rfl

private lemma tetrahedralEdgeEnds_mem_top (i : Fin 6) :
    tetrahedralEdgeEnds i ∈ (⊤ : SimpleGraph (Fin 4)).edgeSet := by
  fin_cases i
  all_goals
    dsimp only [tetrahedralEdgeEnds]
    rw [SimpleGraph.mem_edgeSet]
    decide

/-- Explicit `Graph.Iso` between `tetrahedralGraph` and `Graph.ofSimpleGraph ⊤` ($K_4$). -/
noncomputable def tetrahedralCompleteGraphIso :
    tetrahedralGraph.Iso (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))) where
  vertexEquiv := ⟨fun x ↦ ⟨x.1, trivial⟩, fun x ↦ ⟨x.1, trivial⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  edgeEquiv := Equiv.ofBijective
    (fun e : E(tetrahedralGraph) ↦ ⟨tetrahedralEdgeEnds e.1, tetrahedralEdgeEnds_mem_top e.1⟩)
    ⟨fun a b h ↦ Subtype.ext (tetrahedralEdgeEnds_injective (congrArg Subtype.val h)), by
      rintro ⟨p, hp⟩
      change p ∈ (⊤ : SimpleGraph (Fin 4)).edgeSet at hp
      induction p with | h u v =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at hp
      have hex : ∀ x y : Fin 4, x ≠ y → ∃ i : Fin 6, tetrahedralEdgeEnds i = s(x, y) := by
        decide
      obtain ⟨i, hi⟩ := hex u v hp
      exact ⟨⟨i, trivial⟩, Subtype.ext hi⟩⟩
  map_isLink_iff e x y := by
    change (tetrahedralEdgeEnds e.1 = s(x.1, y.1) ∧
      tetrahedralEdgeEnds e.1 ∈ (⊤ : SimpleGraph (Fin 4)).edgeSet) ↔
        tetrahedralEdgeEnds e.1 = s(x.1, y.1)
    exact and_iff_left (tetrahedralEdgeEnds_mem_top e.1)

/-! ### 3. Tetrahedral loop polynomials, quartic factorization, and roots -/

/-- Inhomogeneous loop polynomial $P_{\mathcal{T}}[Y_1, \dots, Y_6]$ (Eq. (12)). -/
def tetrahedralLoopPoly (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ : ℂ) : ℂ :=
  1 + Y₁ * Y₂ * Y₆ + Y₁ * Y₅ * Y₃ + Y₄ * Y₂ * Y₃ + Y₄ * Y₅ * Y₆ +
    Y₁ * Y₂ * Y₄ * Y₅ + Y₂ * Y₃ * Y₅ * Y₆ + Y₁ * Y₃ * Y₄ * Y₆
/-- Definitional unfolding of `tetrahedralLoopPoly`. -/
theorem tetrahedralLoopPoly_def (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ : ℂ) :
    tetrahedralLoopPoly Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ =
      1 + Y₁ * Y₂ * Y₆ + Y₁ * Y₅ * Y₃ + Y₄ * Y₂ * Y₃ + Y₄ * Y₅ * Y₆ +
        Y₁ * Y₂ * Y₄ * Y₅ + Y₂ * Y₃ * Y₅ * Y₆ + Y₁ * Y₃ * Y₄ * Y₆ := by rfl

/-- Inhomogeneous loop polynomial $P_T[Y_1, \dots, Y_6]$ of the dual tetrahedron $T$ (Eq. (21)). -/
def dualTetrahedronLoopPoly (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ : ℂ) : ℂ :=
  1 + Y₁ * Y₂ * Y₃ + Y₁ * Y₅ * Y₆ + Y₄ * Y₅ * Y₃ + Y₄ * Y₂ * Y₆ +
    Y₁ * Y₂ * Y₄ * Y₅ + Y₂ * Y₃ * Y₅ * Y₆ + Y₁ * Y₃ * Y₄ * Y₆
/-- Definitional unfolding of `dualTetrahedronLoopPoly`. -/
theorem dualTetrahedronLoopPoly_def (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ : ℂ) :
    dualTetrahedronLoopPoly Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ =
      1 + Y₁ * Y₂ * Y₃ + Y₁ * Y₅ * Y₆ + Y₄ * Y₅ * Y₃ + Y₄ * Y₂ * Y₆ +
        Y₁ * Y₂ * Y₄ * Y₅ + Y₂ * Y₃ * Y₅ * Y₆ + Y₁ * Y₃ * Y₄ * Y₆ := by rfl

/-- Swapping `(Y₁, Y₂, Y₃) ↔ (Y₄, Y₅, Y₆)` relates $P_T$ and $P_{\mathcal{T}}$ (Eq. (21)). -/
theorem dualTetrahedronLoopPoly_eq_swap (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ : ℂ) :
    dualTetrahedronLoopPoly Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ = tetrahedralLoopPoly Y₄ Y₅ Y₆ Y₁ Y₂ Y₃ := by
  rw [dualTetrahedronLoopPoly_def, tetrahedralLoopPoly_def]; ring

private def fin4BoolEquiv : (Fin 4 → Bool) ≃ Bool × Bool × Bool × Bool where
  toFun σ := (σ 0, σ 1, σ 2, σ 3)
  invFun p | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2.1 | 3 => p.2.2.2
  left_inv σ := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl
private def tetSrc : Fin 6 → Fin 4 | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 1
private def tetDst : Fin 6 → Fin 4 | 0 => 3 | 1 => 3 | 2 => 3 | 3 => 1 | 4 => 2 | 5 => 2

/-- Evaluation of `loopPolynomial tetrahedralGraph` as `tetrahedralLoopPoly` (Eq. (12)). -/
theorem loopPolynomial_tetrahedralGraph (Y : Fin 6 → ℂ) :
    loopPolynomial tetrahedralGraph (fun e ↦ Y e.1) =
      tetrahedralLoopPoly (Y 0) (Y 1) (Y 2) (Y 3) (Y 4) (Y 5) := by
  rw [loopPolynomial_eq_inv_two_pow_sum_univ tetrahedralGraph vertexSet_tetrahedralGraph
    edgeSet_tetrahedralGraph tetSrc tetDst (fun e ↦ by fin_cases e <;> rfl) Y]
  simp_rw [ofReal_isingSpin_eq_spinC, Fin.prod_univ_six]
  refine Eq.trans (congrArg _ (sum_univ_equiv fin4BoolEquiv _
    (fun p : Bool × Bool × Bool × Bool ↦
      (1 + Y 0 * (spinC p.2.2.1 * spinC p.2.2.2)) * (1 + Y 1 * (spinC p.2.1 * spinC p.2.2.2)) *
      (1 + Y 2 * (spinC p.1 * spinC p.2.2.2)) * (1 + Y 3 * (spinC p.1 * spinC p.2.1)) *
      (1 + Y 4 * (spinC p.1 * spinC p.2.2.1)) * (1 + Y 5 * (spinC p.2.1 * spinC p.2.2.1)))
    fun σ ↦ ?_)) ?_
  · dsimp only [tetSrc, tetDst, fin4BoolEquiv, Equiv.coe_fn_mk]
  · simp_rw [Fintype.sum_prod_type]
    simp only [Fintype.card_fin, Fintype.sum_bool, spinC, Bool.cond_true, Bool.cond_false,
      tetrahedralLoopPoly_def]; ring

/-- Evaluation of `loopPolynomial dualTetrahedronGraph` as `dualTetrahedronLoopPoly` (Eq. (21)). -/
theorem loopPolynomial_dualTetrahedronGraph (Y : Fin 6 → ℂ) :
    loopPolynomial dualTetrahedronGraph (fun e ↦ Y e.1) =
      dualTetrahedronLoopPoly (Y 0) (Y 1) (Y 2) (Y 3) (Y 4) (Y 5) := by
  let sd : Fin 6 → Fin 4 | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 1 | 5 => 0
  let td : Fin 6 → Fin 4 | 0 => 1 | 1 => 2 | 2 => 2 | 3 => 3 | 4 => 3 | 5 => 3
  rw [loopPolynomial_eq_inv_two_pow_sum_univ dualTetrahedronGraph vertexSet_dualTetrahedronGraph
    edgeSet_dualTetrahedronGraph sd td (fun e ↦ by fin_cases e <;> rfl) Y,
    dualTetrahedronLoopPoly_eq_swap]
  have htet := loopPolynomial_tetrahedralGraph (Y ∘ tetDualEdgeSwap)
  rw [loopPolynomial_eq_inv_two_pow_sum_univ tetrahedralGraph vertexSet_tetrahedralGraph
    edgeSet_tetrahedralGraph tetSrc tetDst (fun e ↦ by fin_cases e <;> rfl)
    (Y ∘ tetDualEdgeSwap)] at htet
  have hs (e : Fin 6) : sd e = tetSrc (tetDualEdgeSwap e) := by fin_cases e <;> rfl
  have ht (e : Fin 6) : td e = tetDst (tetDualEdgeSwap e) := by fin_cases e <;> rfl
  have hsw (e : Fin 6) : tetDualEdgeSwap.symm e = tetDualEdgeSwap e := by fin_cases e <;> rfl
  refine Eq.trans (congrArg _ (Finset.sum_congr rfl fun σ _ ↦ ?_)) htet
  exact Fintype.prod_equiv tetDualEdgeSwap.symm _ _ fun e ↦ by
    simp only [comp_apply, hs, ht, hsw, tetDualEdgeSwap_self]

/-- Homogeneous tetrahedral loop polynomial $P_{\mathcal{T}}^{\mathrm{homo}}[Y] = 1 + 4Y^3 + 3Y^4$.
-/
def tetrahedralHomoLoopPoly (Y : ℂ) : ℂ := 1 + 4 * Y ^ 3 + 3 * Y ^ 4
/-- Definitional unfolding of `tetrahedralHomoLoopPoly`. -/
theorem tetrahedralHomoLoopPoly_def (Y : ℂ) :
    tetrahedralHomoLoopPoly Y = 1 + 4 * Y ^ 3 + 3 * Y ^ 4 := by rfl
/-- Homogeneous specialization of `loopPolynomial tetrahedralGraph` (Eq. (13)). -/
theorem loopPolynomial_tetrahedralGraph_const (Y : ℂ) :
    loopPolynomial tetrahedralGraph (fun _ ↦ Y) = tetrahedralHomoLoopPoly Y := by
  rw [loopPolynomial_tetrahedralGraph (fun _ ↦ Y), tetrahedralLoopPoly_def,
    tetrahedralHomoLoopPoly_def]; ring

/-- Equilateral tetrahedron geometric coupling $Y_{\mathcal{T}}^{(0)} = (1 + i\sqrt{2}) / 3$. -/
noncomputable def equilateralTetrahedronCoupling : ℂ := (1 + Complex.I * (Real.sqrt 2 : ℂ)) / 3
/-- Definitional unfolding of `equilateralTetrahedronCoupling`. -/
theorem equilateralTetrahedronCoupling_def :
    equilateralTetrahedronCoupling = (1 + Complex.I * (Real.sqrt 2 : ℂ)) / 3 := by rfl
/-- Complex conjugate $\overline{Y_{\mathcal{T}}^{(0)}} = (1 - i\sqrt{2}) / 3$ (Eq. (15)). -/
theorem star_equilateralTetrahedronCoupling :
    star equilateralTetrahedronCoupling = (1 - Complex.I * (Real.sqrt 2 : ℂ)) / 3 := by
  rw [equilateralTetrahedronCoupling_def]; simp [sub_eq_add_neg]

/-- Exact quartic factorization of `tetrahedralHomoLoopPoly` (Eq. (13)). -/
theorem tetrahedralHomoLoopPoly_factorization (Y : ℂ) :
    tetrahedralHomoLoopPoly Y =
      3 * (Y + 1) ^ 2 * (Y - star equilateralTetrahedronCoupling) *
        (Y - equilateralTetrahedronCoupling) := by
  have hsq2 : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [tetrahedralHomoLoopPoly_def, star_equilateralTetrahedronCoupling,
    equilateralTetrahedronCoupling_def]
  calc 1 + 4 * Y ^ 3 + 3 * Y ^ 4 =
        3 * (Y + 1) ^ 2 * (Y ^ 2 - (2 / 3 : ℂ) * Y + (1 + 2) / 9) := by ring
    _ = 3 * (Y + 1) ^ 2 * (Y ^ 2 - (2 / 3 : ℂ) * Y +
          (1 - Complex.I ^ 2 * ((Real.sqrt 2 : ℂ)) ^ 2) / 9) := by rw [Complex.I_sq, hsq2]; ring
    _ = _ := by ring

/-- Complete root classification of `tetrahedralHomoLoopPoly` (Eqs. (13)–(15)). -/
theorem tetrahedralHomoLoopPoly_eq_zero_iff (Y : ℂ) :
    tetrahedralHomoLoopPoly Y = 0 ↔
      Y = -1 ∨ Y = equilateralTetrahedronCoupling ∨ Y = star equilateralTetrahedronCoupling := by
  rw [tetrahedralHomoLoopPoly_factorization]; have h3 : (3 : ℂ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, h3, false_or, sq_eq_zero_iff, add_eq_zero_iff_eq_neg, sub_eq_zero]; tauto

/-! ### 4. Genuine 3D regular equilateral tetrahedron in `EuclideanSpace ℝ (Fin 3)` -/

/-- Vertices of a regular 3D tetrahedron in `EuclideanSpace ℝ (Fin 3)`. -/
def regTetVertex : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => vec3 1 1 1 | 1 => vec3 1 (-1) (-1) | 2 => vec3 (-1) 1 (-1) | 3 => vec3 (-1) (-1) 1
/-- Matrix characterization of `regTetVertex`. -/
theorem regTetVertex_def :
    regTetVertex = ![vec3 1 1 1, vec3 1 (-1) (-1), vec3 (-1) 1 (-1), vec3 (-1) (-1) 1] := by
  ext i j; fin_cases i <;> rfl
@[simp, grind =] theorem regTetVertex_zero : regTetVertex 0 = vec3 1 1 1 := by rfl
@[simp, grind =] theorem regTetVertex_one : regTetVertex 1 = vec3 1 (-1) (-1) := by rfl
@[simp, grind =] theorem regTetVertex_two : regTetVertex 2 = vec3 (-1) 1 (-1) := by rfl
@[simp, grind =] theorem regTetVertex_three : regTetVertex 3 = vec3 (-1) (-1) 1 := by rfl
/-- All six pairwise distances among `regTetVertex` equal $2\sqrt{2}$. -/
theorem dist_regTetVertex {i j : Fin 4} (hij : i ≠ j) :
    dist (regTetVertex i) (regTetVertex j) = 2 * Real.sqrt 2 := by
  have hsq : dist (regTetVertex i) (regTetVertex j) ^ 2 = (2 * Real.sqrt 2) ^ 2 := by
    rw [dist_eq_norm, mul_pow, Real.sq_sqrt (by norm_num)]
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij
            | (dsimp only [regTetVertex]; rw [vec3_sub, norm_sq_vec3]; norm_num)
  exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq
/-- Every face interior angle of `regTetVertex` equals $\pi / 3$. -/
theorem angle_regTetVertex {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∠ (regTetVertex j) (regTetVertex i) (regTetVertex k) = Real.pi / 3 := by
  have hlc := EuclideanGeometry.law_cos (regTetVertex j) (regTetVertex i) (regTetVertex k)
  rw [dist_regTetVertex hjk, dist_regTetVertex hij.symm, dist_regTetVertex hik.symm] at hlc
  have hd2 : 2 * Real.sqrt 2 * (2 * Real.sqrt 2) = 8 := by
    rw [show 2 * Real.sqrt 2 * (2 * Real.sqrt 2) = 4 * Real.sqrt 2 ^ 2 by ring,
      Real.sq_sqrt (by norm_num)]; norm_num
  have hd3 : 2 * (2 * Real.sqrt 2) * (2 * Real.sqrt 2) = 16 := by linear_combination 2 * hd2
  rw [hd2, hd3] at hlc
  exact Real.injOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ (by rw [Real.cos_pi_div_three]; linarith)
/-- Every face half-angle tangent of `regTetVertex` equals $\tan(\pi / 6) = 1 / \sqrt{3}$. -/
theorem tan_half_angle_regTetVertex {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Real.tan (∠ (regTetVertex j) (regTetVertex i) (regTetVertex k) / 2) = 1 / Real.sqrt 3 := by
  rw [angle_regTetVertex hij hik hjk, show (Real.pi / 3) / 2 = Real.pi / 6 by ring,
    Real.tan_pi_div_six]
/-- Any three distinct vertices of `regTetVertex` are non-collinear. -/
theorem not_collinear_regTetVertex {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ¬Collinear ℝ
      ({regTetVertex i, regTetVertex j, regTetVertex k} : Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [← triangleNormal_ne_zero_iff, ← norm_ne_zero_iff, norm_triangleNormal,
    dist_regTetVertex hij, dist_regTetVertex hik, angle_regTetVertex hij hik hjk,
    Real.sin_pi_div_three]; positivity
/-- Outward-oriented cyclic vertex triples for the four faces of `regTetVertex`. -/
def regTetFace : Fin 4 → Fin 4 × Fin 4 × Fin 4
  | 0 => (1, 3, 2) | 1 => (0, 2, 3) | 2 => (0, 3, 1) | 3 => (0, 1, 2)
/-- Matrix characterization of `regTetFace`. -/
theorem regTetFace_def : regTetFace = ![(1, 3, 2), (0, 2, 3), (0, 3, 1), (0, 1, 2)] := by
  ext i <;> fin_cases i <;> rfl
private def regTetFaceNormal : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => vec3 (-2) (-2) (-2) | 1 => vec3 (-2) 2 2 | 2 => vec3 2 (-2) 2 | 3 => vec3 2 2 (-2)
private lemma triangleNormal_regTetFace_eq (f : Fin 4) :
    triangleNormal (regTetVertex (regTetFace f).1) (regTetVertex (regTetFace f).2.1)
      (regTetVertex (regTetFace f).2.2) = regTetFaceNormal f := by
  fin_cases f
  all_goals
    dsimp only [regTetFace, regTetFaceNormal, regTetVertex]
    rw [triangleNormal_vec3, vec3_inj]
    norm_num

private lemma norm_regTetFaceNormal (f : Fin 4) : ‖regTetFaceNormal f‖ = Real.sqrt 12 := by
  fin_cases f
  all_goals
    dsimp only [regTetFaceNormal]
    rw [norm_vec3]
    norm_num

/-- Every face in `regTetFace` has strictly positive outward normal projection onto its vertices. -/
theorem inner_triangleNormal_regTetFace_pos (f : Fin 4) :
    0 < ⟪triangleNormal (regTetVertex (regTetFace f).1) (regTetVertex (regTetFace f).2.1)
          (regTetVertex (regTetFace f).2.2), regTetVertex (regTetFace f).1⟫_ℝ := by
  rw [triangleNormal_regTetFace_eq]
  fin_cases f
  all_goals
    dsimp only [regTetFace, regTetFaceNormal, regTetVertex]
    rw [inner_vec3]
    norm_num
/-- Oriented vertex quadruples `(i, j, k, l)` for the six edges `e : Fin 6` of `regTetVertex`. -/
def regTetEdge : Fin 6 → Fin 4 × Fin 4 × Fin 4 × Fin 4
  | 0 => (0, 1, 2, 3) | 1 => (0, 2, 3, 1) | 2 => (1, 2, 0, 3)
  | 3 => (2, 3, 0, 1) | 4 => (1, 3, 2, 0) | 5 => (0, 3, 1, 2)
/-- Matrix characterization of `regTetEdge`. -/
theorem regTetEdge_def :
    regTetEdge = ![(0, 1, 2, 3), (0, 2, 3, 1), (1, 2, 0, 3),
      (2, 3, 0, 1), (1, 3, 2, 0), (0, 3, 1, 2)] := by ext i <;> fin_cases i <;> rfl

/-- Incidence and outward-normal compatibility of `regTetEdge` with $T$, $\mathcal{T}$, and
`regTetFace`. -/
theorem regTetEdge_isLink_and_normals (e : Fin 6) :
    let q := regTetEdge e
    dualTetrahedronGraph.IsLink e q.1 q.2.1 ∧ tetrahedralGraph.IsLink e q.2.2.2 q.2.2.1 ∧
      triangleNormal (regTetVertex q.1) (regTetVertex q.2.1) (regTetVertex q.2.2.1) =
        triangleNormal (regTetVertex (regTetFace q.2.2.2).1)
          (regTetVertex (regTetFace q.2.2.2).2.1) (regTetVertex (regTetFace q.2.2.2).2.2) ∧
      triangleNormal (regTetVertex q.2.1) (regTetVertex q.1) (regTetVertex q.2.2.2) =
        triangleNormal (regTetVertex (regTetFace q.2.2.1).1)
          (regTetVertex (regTetFace q.2.2.1).2.1) (regTetVertex (regTetFace q.2.2.1).2.2) := by
  fin_cases e <;> dsimp only [regTetEdge, regTetFace]
  exacts [⟨rfl, Sym2.eq_swap, rfl, triangleNormal_perm_CAB _ _ _⟩,
    ⟨rfl, rfl, rfl, triangleNormal_perm_CAB _ _ _⟩,
    ⟨rfl, Sym2.eq_swap, triangleNormal_perm_BCA _ _ _, triangleNormal_perm_CAB _ _ _⟩,
    ⟨rfl, Sym2.eq_swap, triangleNormal_perm_BCA _ _ _, triangleNormal_perm_BCA _ _ _⟩,
    ⟨rfl, rfl, rfl, triangleNormal_perm_BCA _ _ _⟩,
    ⟨rfl, Sym2.eq_swap, rfl, triangleNormal_perm_CAB _ _ _⟩]

/-- Every edge of `regTetVertex` is strictly convex (`dihedralTripleProduct = 32 > 0`). -/
theorem dihedralTripleProduct_regTetEdge (e : Fin 6) :
    let q := regTetEdge e
    dihedralTripleProduct (regTetVertex q.1) (regTetVertex q.2.1) (regTetVertex q.2.2.1)
        (regTetVertex q.2.2.2) = 32 ∧
      0 < dihedralTripleProduct (regTetVertex q.1) (regTetVertex q.2.1) (regTetVertex q.2.2.1)
        (regTetVertex q.2.2.2) := by
  obtain ⟨_, _, hN1, hN2⟩ := regTetEdge_isLink_and_normals e
  have hval : dihedralTripleProduct (regTetVertex (regTetEdge e).1)
      (regTetVertex (regTetEdge e).2.1) (regTetVertex (regTetEdge e).2.2.1)
      (regTetVertex (regTetEdge e).2.2.2) = 32 := by
    rw [dihedralTripleProduct_def, hN1, hN2, triangleNormal_regTetFace_eq,
      triangleNormal_regTetFace_eq]
    fin_cases e
    all_goals
      dsimp only [regTetEdge, regTetFaceNormal, regTetVertex]
      rw [vec3_sub, cross3_vec3, inner_vec3]
      norm_num
  exact ⟨hval, by linarith⟩

/-- Every edge of `regTetVertex` has `cos (unsignedDihedralAngle ...) = -1 / 3` (Eq. (14)). -/
theorem cos_unsignedDihedralAngle_regTetEdge (e : Fin 6) :
    let q := regTetEdge e
    Real.cos (unsignedDihedralAngle (regTetVertex q.1) (regTetVertex q.2.1)
      (regTetVertex q.2.2.1) (regTetVertex q.2.2.2)) = -1 / 3 := by
  obtain ⟨_, _, hN1, hN2⟩ := regTetEdge_isLink_and_normals e
  have hsqrt12 : Real.sqrt 12 * Real.sqrt 12 = 12 := Real.mul_self_sqrt (by norm_num)
  dsimp only
  rw [cos_unsignedDihedralAngle, hN1, hN2, triangleNormal_regTetFace_eq,
    triangleNormal_regTetFace_eq, norm_regTetFaceNormal, norm_regTetFaceNormal, hsqrt12]
  fin_cases e
  all_goals
    dsimp only [regTetEdge, regTetFaceNormal]
    rw [inner_vec3]
    norm_num

/-- Every edge of `regTetVertex` has `cos (signedDihedralAngle ...) = -1 / 3`. -/
theorem cos_signedDihedralAngle_regTetEdge (e : Fin 6) :
    let q := regTetEdge e
    Real.cos (signedDihedralAngle (regTetVertex q.1) (regTetVertex q.2.1)
      (regTetVertex q.2.2.1) (regTetVertex q.2.2.2)) = -1 / 3 := by
  dsimp only; rw [signedDihedralAngle_of_nonneg (dihedralTripleProduct_regTetEdge e).2.le]
  exact cos_unsignedDihedralAngle_regTetEdge e

/-- Three-dimensional `edgeGeometricCoupling` along edge `e : Fin 6` of `regTetVertex`. -/
noncomputable def regTetEdgeCoupling (e : Fin 6) : ℂ :=
  let q := regTetEdge e
  edgeGeometricCoupling (regTetVertex q.1) (regTetVertex q.2.1) (regTetVertex q.2.2.1)
    (regTetVertex q.2.2.2)
/-- Definitional unfolding of `regTetEdgeCoupling`. -/
theorem regTetEdgeCoupling_def (e : Fin 6) :
    regTetEdgeCoupling e = let q := regTetEdge e
      edgeGeometricCoupling (regTetVertex q.1) (regTetVertex q.2.1) (regTetVertex q.2.2.1)
        (regTetVertex q.2.2.2) := by rfl

/-- Every `regTetEdgeCoupling` equals `equilateralTetrahedronCoupling` (Eq. (14)). -/
theorem regTetEdgeCoupling_eq (e : Fin 6) :
    regTetEdgeCoupling e = equilateralTetrahedronCoupling := by
  have ⟨hki, hkj, hij, hlj, hli⟩ : let q := regTetEdge e
      q.2.2.1 ≠ q.1 ∧ q.2.2.1 ≠ q.2.1 ∧ q.1 ≠ q.2.1 ∧ q.2.2.2 ≠ q.2.1 ∧ q.2.2.2 ≠ q.1 := by
    fin_cases e <;> decide
  have hsq3 : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hne3 : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hite : (if 0 ≤ dihedralTripleProduct (regTetVertex (regTetEdge e).1)
      (regTetVertex (regTetEdge e).2.1) (regTetVertex (regTetEdge e).2.2.1)
      (regTetVertex (regTetEdge e).2.2.2) then (1 : ℝ) else -1) = 1 := by
    simp only [(dihedralTripleProduct_regTetEdge e).2.le, ↓reduceIte]
  rw [regTetEdgeCoupling_def]; dsimp only
  rw [edgeGeometricCoupling_def, geometricCoupling_def, exp_I_half_signedDihedralAngle,
    cos_unsignedDihedralAngle_regTetEdge e, hite,
    tan_half_angle_regTetVertex hki hkj hij, tan_half_angle_regTetVertex hlj hli hij.symm,
    Real.sqrt_mul_self (by positivity), show (1 + (-1 / 3 : ℝ)) / 2 = 1 / 3 by norm_num,
    show (1 - (-1 / 3 : ℝ)) / 2 = 2 / 3 by norm_num, Real.sqrt_div (by norm_num),
    Real.sqrt_div (by norm_num), Real.sqrt_one, one_mul, equilateralTetrahedronCoupling_def]
  push_cast; field_simp [hne3]; rw [hsq3]; ring

/-- Negative-dihedral-sign coupling across edge `e` equals `star equilateralTetrahedronCoupling`. -/
theorem signedGeometricCoupling_false_regTetEdge (e : Fin 6) :
    let q := regTetEdge e
    signedGeometricCoupling false
        (unsignedDihedralAngle (regTetVertex q.1) (regTetVertex q.2.1)
          (regTetVertex q.2.2.1) (regTetVertex q.2.2.2))
        (∠ (regTetVertex q.1) (regTetVertex q.2.2.1) (regTetVertex q.2.1))
        (∠ (regTetVertex q.2.1) (regTetVertex q.2.2.2) (regTetVertex q.1)) =
      star equilateralTetrahedronCoupling := by
  have heq := edgeGeometricCoupling_eq_signedGeometricCoupling (ε := true)
    (A := regTetVertex (regTetEdge e).1) (B := regTetVertex (regTetEdge e).2.1)
    (C := regTetVertex (regTetEdge e).2.2.1) (D := regTetVertex (regTetEdge e).2.2.2)
    (by simp [(dihedralTripleProduct_regTetEdge e).2.le])
  dsimp only
  rw [← Bool.not_true, signedGeometricCoupling_not, ← heq, ← regTetEdgeCoupling_def,
    regTetEdgeCoupling_eq]

/-- The six 3D `regTetEdgeCoupling`s annihilate `loopPolynomial tetrahedralGraph`. -/
theorem loopPolynomial_tetrahedralGraph_regTetEdgeCoupling_eq_zero :
    loopPolynomial tetrahedralGraph (fun e ↦ regTetEdgeCoupling e.1) = 0 := by
  have hconst : (fun e : E(tetrahedralGraph) ↦ regTetEdgeCoupling e.1) =
      fun _ ↦ equilateralTetrahedronCoupling := funext fun e ↦ regTetEdgeCoupling_eq e.1
  rw [hconst, loopPolynomial_tetrahedralGraph_const, tetrahedralHomoLoopPoly_eq_zero_iff]
  exact Or.inr (Or.inl rfl)
/-- Away from $\cosh(y_e) = 0$, couplings realizing `regTetEdgeCoupling` annihilate $Z$. -/
theorem isingPartition_tetrahedralGraph_eq_zero_of_regTetEdgeCoupling
    {y : E(tetrahedralGraph) → ℂ} (hc : ∀ e, Complex.cosh (y e) ≠ 0)
    (hy : ∀ e, Complex.tanh (y e) = regTetEdgeCoupling e.1) :
    isingPartition tetrahedralGraph y = 0 := by
  rw [isingPartition_eq_zero_iff_loopPolynomial_eq_zero tetrahedralGraph y hc, funext hy]
  exact loopPolynomial_tetrahedralGraph_regTetEdgeCoupling_eq_zero
/-- Non-vacuity witness: non-singular Ising couplings realizing `regTetEdgeCoupling`. -/
theorem exists_isingPartition_tetrahedralGraph_regTetEdgeCoupling_eq_zero :
    ∃ y : E(tetrahedralGraph) → ℂ, (∀ e, Complex.cosh (y e) ≠ 0) ∧
      (∀ e, Complex.tanh (y e) = regTetEdgeCoupling e.1) ∧
      isingPartition tetrahedralGraph y = 0 := by
  have hre : equilateralTetrahedronCoupling.re = 1 / 3 := by
    rw [equilateralTetrahedronCoupling_def]; simp
  obtain ⟨y₀, hy₀_cosh, hy₀_tanh⟩ :=
    exists_cosh_ne_zero_and_tanh_eq (w := equilateralTetrahedronCoupling)
      (fun hEq ↦ by rw [hEq] at hre; norm_num at hre)
      (fun hEq ↦ by rw [hEq] at hre; norm_num at hre)
  exact ⟨fun _ ↦ y₀, fun _ ↦ hy₀_cosh, fun e ↦ hy₀_tanh.trans (regTetEdgeCoupling_eq e.1).symm,
    isingPartition_tetrahedralGraph_eq_zero_of_regTetEdgeCoupling
      (fun _ ↦ hy₀_cosh) (fun e ↦ hy₀_tanh.trans (regTetEdgeCoupling_eq e.1).symm)⟩

/-! ### 5. Kramers–Wannier duality on the tetrahedron -/

private lemma tetrahedralLoopPoly_kramersWannier_aux (Y : Fin 6 → ℂ) (hY : ∀ i, 1 + Y i ≠ 0) :
    tetrahedralLoopPoly (kramersWannier (Y 0)) (kramersWannier (Y 1)) (kramersWannier (Y 2))
        (kramersWannier (Y 3)) (kramersWannier (Y 4)) (kramersWannier (Y 5)) =
      (8 / ∏ i : Fin 6, (1 + Y i)) *
        dualTetrahedronLoopPoly (Y 0) (Y 1) (Y 2) (Y 3) (Y 4) (Y 5) := by
  have h0 := hY 0; have h1 := hY 1; have h2 := hY 2
  have h3 := hY 3; have h4 := hY 4; have h5 := hY 5
  rw [Fin.prod_univ_six, tetrahedralLoopPoly_def, dualTetrahedronLoopPoly_def]
  simp only [kramersWannier_def]; field_simp [h0, h1, h2, h3, h4, h5]; ring
/-- Inhomogeneous Kramers–Wannier duality between $\mathcal{T}$ and $T$ (Eq. (21)). -/
theorem loopPolynomial_tetrahedralGraph_kramersWannier (Y : Fin 6 → ℂ) (hY : ∀ i, 1 + Y i ≠ 0) :
    loopPolynomial tetrahedralGraph (fun e ↦ kramersWannier (Y e.1)) =
      (8 / ∏ i : Fin 6, (1 + Y i)) * loopPolynomial dualTetrahedronGraph (fun e ↦ Y e.1) := by
  rw [loopPolynomial_tetrahedralGraph (fun i ↦ kramersWannier (Y i)),
    loopPolynomial_dualTetrahedronGraph Y]
  exact tetrahedralLoopPoly_kramersWannier_aux Y hY
/-- Equivalent inhomogeneous Kramers–Wannier duality via opposite-edge swap (Eq. (21)). -/
theorem loopPolynomial_tetrahedralGraph_kramersWannier_eq_swap (Y : Fin 6 → ℂ)
    (hY : ∀ i, 1 + Y i ≠ 0) :
    loopPolynomial tetrahedralGraph (fun e ↦ kramersWannier (Y e.1)) =
      (8 / ∏ i : Fin 6, (1 + Y i)) *
        tetrahedralLoopPoly (Y 3) (Y 4) (Y 5) (Y 0) (Y 1) (Y 2) := by
  rw [loopPolynomial_tetrahedralGraph_kramersWannier Y hY, loopPolynomial_dualTetrahedronGraph,
    dualTetrahedronLoopPoly_eq_swap]
/-- Homogeneous Kramers–Wannier self-duality of `tetrahedralHomoLoopPoly` (Eq. (22)). -/
theorem tetrahedralHomoLoopPoly_kramersWannier {Y : ℂ} (hY : 1 + Y ≠ 0) :
    tetrahedralHomoLoopPoly (kramersWannier Y) =
      (8 / (1 + Y) ^ 6) * tetrahedralHomoLoopPoly Y := by
  have h := tetrahedralLoopPoly_kramersWannier_aux (fun _ ↦ Y) (fun _ ↦ hY)
  rw [dualTetrahedronLoopPoly_eq_swap, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  have hc (X : ℂ) : tetrahedralLoopPoly X X X X X X = tetrahedralHomoLoopPoly X := by
    rw [tetrahedralLoopPoly_def, tetrahedralHomoLoopPoly_def]; ring
  rwa [hc, hc] at h
/-- Root preservation of `tetrahedralHomoLoopPoly` under `kramersWannier` away from $-1$. -/
theorem tetrahedralHomoLoopPoly_kramersWannier_eq_zero_iff {Y : ℂ} (hY : 1 + Y ≠ 0) :
    tetrahedralHomoLoopPoly (kramersWannier Y) = 0 ↔ tetrahedralHomoLoopPoly Y = 0 := by
  rw [tetrahedralHomoLoopPoly_kramersWannier hY]
  have hpre : (8 : ℂ) / (1 + Y) ^ 6 ≠ 0 := div_ne_zero (by norm_num) (pow_ne_zero 6 hY)
  exact ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left hpre, fun h ↦ by rw [h, mul_zero]⟩
/-- Explicit Kramers–Wannier root exchange $\mathcal{D}[Y_{\mathcal{T}}^{(0)}] =
\overline{Y_{\mathcal{T}}^{(0)}}$ (Eq. (23)). -/
theorem kramersWannier_equilateralTetrahedronCoupling :
    kramersWannier equilateralTetrahedronCoupling = star equilateralTetrahedronCoupling := by
  have hden : 1 + equilateralTetrahedronCoupling ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    rw [equilateralTetrahedronCoupling_def] at hre; simp at hre; norm_num at hre
  have hsq2 : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h3 : (3 : ℂ) ≠ 0 := by norm_num
  rw [kramersWannier_def, div_eq_iff hden, star_equilateralTetrahedronCoupling,
    equilateralTetrahedronCoupling_def]; field_simp [h3]
  calc 3 * (3 - (1 + Complex.I * ↑(Real.sqrt 2))) = 6 - 3 * Complex.I * ↑(Real.sqrt 2) := by ring
    _ = 4 - 3 * Complex.I * ↑(Real.sqrt 2) - Complex.I ^ 2 * ((Real.sqrt 2 : ℂ)) ^ 2 := by
      rw [Complex.I_sq, hsq2]; ring
    _ = (1 - Complex.I * ↑(Real.sqrt 2)) * (3 + (1 + Complex.I * ↑(Real.sqrt 2))) := by ring
/-- Dual conjugate root exchange $\mathcal{D}[\overline{Y_{\mathcal{T}}^{(0)}}] =
Y_{\mathcal{T}}^{(0)}$ (Eq. (23)). -/
theorem kramersWannier_star_equilateralTetrahedronCoupling :
    kramersWannier (star equilateralTetrahedronCoupling) = equilateralTetrahedronCoupling := by
  rw [kramersWannier_star, kramersWannier_equilateralTetrahedronCoupling, star_star]

private lemma exp_mul_spinC_mul (u : ℂ) (b₁ b₂ : Bool) :
    Complex.exp (u * (spinC b₁ * spinC b₂)) =
      Complex.exp u * (if b₁ = b₂ then 1 else dualLowTempCoupling u) := by
  cases b₁
  · cases b₂
    · simp [spinC]
    · simp only [spinC, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ↓reduceIte,
        dualLowTempCoupling_def, ← Complex.exp_add]
      congr 1
      ring
  · cases b₂
    · simp only [spinC, Bool.cond_true, Bool.cond_false, Bool.true_eq_false, ↓reduceIte,
        dualLowTempCoupling_def, ← Complex.exp_add]
      congr 1
      ring
    · simp [spinC]

private lemma prod_univ_equiv {α β : Type*} {ft : Fintype α} [Fintype β] (e : α ≃ β)
    (f : α → ℂ) (g : β → ℂ) (h : ∀ x, f x = g (e x)) :
    ∏ x ∈ @Finset.univ α ft, f x = ∏ y, g y := by
  have : Fintype α := ft
  rw [Subsingleton.elim ft this]
  exact Fintype.prod_equiv e f g h

/-- Exact low-temperature domain-wall expansion on the tetrahedral graph (Section I.B, Footnote 2,
lines 985–991, including the factor $2$ from global $\mathbb{Z}_2$ spin-flip symmetry):
$Z_{\mathcal{T}}[y] = 2 \left(\prod_{i=1}^6 e^{y_i}\right) P_T[e^{-2y_1}, \dots, e^{-2y_6}]$. -/
theorem isingPartition_tetrahedralGraph_eq_two_mul_exp_mul_dualLoopPolynomial (y : Fin 6 → ℂ) :
    isingPartition tetrahedralGraph (fun e ↦ y e.1) =
      2 * (∏ i : Fin 6, Complex.exp (y i)) *
        loopPolynomial dualTetrahedronGraph (fun e ↦ dualLowTempCoupling (y e.1)) := by
  let vEq : V(tetrahedralGraph) ≃ Fin 4 :=
    ⟨Subtype.val, fun x ↦ ⟨x, trivial⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eEq : E(tetrahedralGraph) ≃ Fin 6 :=
    ⟨Subtype.val, fun e ↦ ⟨e, trivial⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let σEq : (V(tetrahedralGraph) → Bool) ≃ (Fin 4 → Bool) :=
    ⟨fun σ x ↦ σ (vEq.symm x), fun σ x ↦ σ (vEq x), fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [isingPartition_def,
    loopPolynomial_dualTetrahedronGraph (fun i ↦ dualLowTempCoupling (y i))]
  refine Eq.trans (sum_univ_equiv σEq _
    (fun σ : Fin 4 → Bool ↦
      (∏ i : Fin 6, Complex.exp (y i)) *
        ∏ i : Fin 6, if σ (tetSrc i) = σ (tetDst i) then 1 else dualLowTempCoupling (y i))
    fun σ ↦ ?_) ?_
  · rw [← Finset.prod_mul_distrib]
    refine prod_univ_equiv eEq _ _ fun e ↦ ?_
    have hlink :
        tetrahedralGraph.IsLink e.1 (vEq.symm (tetSrc e.1)).1 (vEq.symm (tetDst e.1)).1 := by
      rcases e with ⟨i, _⟩
      fin_cases i <;> rfl
    rw [edgeSpinProd_eq_of_isLink tetrahedralGraph σ hlink, Complex.ofReal_mul,
      ofReal_isingSpin_eq_spinC, ofReal_isingSpin_eq_spinC]
    exact exp_mul_spinC_mul (y e.1) (σ (vEq.symm (tetSrc e.1))) (σ (vEq.symm (tetDst e.1)))
  · rw [← Finset.mul_sum, mul_comm (2 : ℂ), mul_assoc]
    congr 1
    simp_rw [Fin.prod_univ_six]
    refine Eq.trans (sum_univ_equiv fin4BoolEquiv _
      (fun p : Bool × Bool × Bool × Bool ↦
        (if p.2.2.1 = p.2.2.2 then 1 else dualLowTempCoupling (y 0)) *
        (if p.2.1 = p.2.2.2 then 1 else dualLowTempCoupling (y 1)) *
        (if p.1 = p.2.2.2 then 1 else dualLowTempCoupling (y 2)) *
        (if p.1 = p.2.1 then 1 else dualLowTempCoupling (y 3)) *
        (if p.1 = p.2.2.1 then 1 else dualLowTempCoupling (y 4)) *
        (if p.2.1 = p.2.2.1 then 1 else dualLowTempCoupling (y 5)))
      fun σ ↦ rfl) ?_
    simp_rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true,
      dualTetrahedronLoopPoly_def]
    ring

/-- Shared-carrier counterexample at zero coupling $y = 0$ showing that the unscaled low-temperature
formula in Section I.B, Footnote 2 (line 986, omitting the global $\mathbb{Z}_2$ spin-flip factor
$2$) evaluates to $8$ whereas `isingPartition tetrahedralGraph 0 = 16`. -/
theorem isingPartition_tetrahedralGraph_zero_ne_unscaled_dualLoopPolynomial :
    isingPartition tetrahedralGraph 0 = 16 ∧
      (∏ _i : Fin 6, Complex.exp (0 : ℂ)) *
          loopPolynomial dualTetrahedronGraph (fun _ ↦ dualLowTempCoupling 0) = 8 ∧
      isingPartition tetrahedralGraph 0 ≠
        (∏ _i : Fin 6, Complex.exp (0 : ℂ)) *
          loopPolynomial dualTetrahedronGraph (fun _ ↦ dualLowTempCoupling 0) := by
  have hZ : isingPartition tetrahedralGraph 0 = 16 := by
    change isingPartition tetrahedralGraph (fun _ ↦ (0 : ℂ)) = 16
    rw [isingPartition_tetrahedralGraph_eq_two_mul_exp_mul_dualLoopPolynomial (fun _ ↦ 0),
      loopPolynomial_dualTetrahedronGraph (fun _ ↦ dualLowTempCoupling 0),
      dualLowTempCoupling_zero, dualTetrahedronLoopPoly_def]
    norm_num
  have hR :
      (∏ _i : Fin 6, Complex.exp (0 : ℂ)) *
          loopPolynomial dualTetrahedronGraph (fun _ ↦ dualLowTempCoupling 0) = 8 := by
    rw [loopPolynomial_dualTetrahedronGraph (fun _ ↦ dualLowTempCoupling 0),
      dualLowTempCoupling_zero, dualTetrahedronLoopPoly_def]
    norm_num
  exact ⟨hZ, hR, by rw [hZ, hR]; norm_num⟩

end Papers.arxiv_2409_11109
