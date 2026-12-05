module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iñaki Garay, Etera R. Livine, "Geometric
   Formula for 2d Ising Zeros: Examples & Numerics", arXiv:2409.11109v2,
   https://arxiv.org/abs/2409.11109v2, DOI: https://doi.org/10.1016/j.geomphys.2024.105406.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import Mathlib.Combinatorics.Graph.Simple
public import Papers.arxiv_2409_11109.CirclePattern
public import Papers.arxiv_2409_11109.KramersWannier
public import Papers.arxiv_2409_11109.LoopPolynomial
public import TauCeti.Combinatorics.Graph.Isomorphism
import Mathlib.Topology.Algebra.Order.Field

/-!
# Square-Base Pyramid Geometry, Ising Loop-Polynomial Zeros, and Kramers–Wannier Duality

Formalizes Section I.C (*Example: the Pyramid*) of Iñaki Garay and Etera R. Livine, *Geometric
Formula for 2d Ising Zeros: Examples & Numerics* (`arXiv:2409.11109v2`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations & source correspondence (`IsingCheck-arxiv-vf.tex`, Section I.C)
* Lines 1040–1106 & 1177–1183: `pyramidGraph`, `pyramidGraphIsoWheel`, `pyramidDualIso`,
  `pyramidLoopPoly`, `loopPolynomial_pyramidGraph`.
* Lines 1108–1175: `pyrBaseCircle`, `tan_pi_div_eight`, `pyrBase0`,
  `pyrBase1`, `pyrBase2`, `pyrBase3`, `pyrSummit`, `tan_half_pyrSummitAngle`,
  `tan_half_pyrBaseAngle`, `pyramidBaseCoupling_sq`, `pyramidSummitCoupling_eq`,
  `pyramidCouplings_eq_unsignedDihedralAngle_of_nonneg`.
* Lines 1184–1230 & Footnote 3: `pyramidLoopPoly_geometric_eq_zero`, `pyramid_zero_height_check`,
  `loopPolynomial_pyramidGraph_geometric_eq_zero`, `tendsto_pyramidSummitCoupling_atTop`,
  `isingPartition_pyramidGraph_eq_zero_of_geometric`, `pyramidSummitCoupling_sqrt_two`.
* Lines 1231–1258 & errata (lines 1233–1235 omit `16 = 2^4`, refuted at `(0, 0)` where `16 ≠ 1`):
  `pyramidLoopPoly_kramersWannier`, `loopPolynomial_pyramidGraph_kramersWannier_unscaled_ne`,
  `pyramidBaseCoupling_sq_ne_kramersWannier_equilateral_sq`, `equilateralDualComplexHeight`,
  `complexPyramidBaseCouplingSq_equilateralDualComplexHeight`,
  `exists_sqrt_complexPyramidSummitCoupling_eq_kramersWannier`.
-/
public section
namespace Papers.arxiv_2409_11109
open Finset Function Set Graph
open Filter (Tendsto atTop atBot)
open scoped EuclideanGeometry InnerProductSpace
/-! ### 1. Pyramidal Wheel Graph, Self-Duality, and Loop Polynomial -/
private def pyramidSrc : Fin 8 → Fin 5
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 0 | 5 => 1 | 6 => 2 | 7 => 3
private def pyramidTgt : Fin 8 → Fin 5
  | 0 => 4 | 1 => 4 | 2 => 4 | 3 => 4 | 4 => 1 | 5 => 2 | 6 => 3 | 7 => 0
private def pyramidEnds (e : Fin 8) : Sym2 (Fin 5) := s(pyramidSrc e, pyramidTgt e)
/-- The pyramidal multigraph ($W_4$ wheel graph on `Fin 5` and `Fin 8`), with lateral face nodes
`0..3`, square-base node `4`, base links `0..3`, and lateral/summit links `4..7`. -/
def pyramidGraph : Graph (Fin 5) (Fin 8) where
  vertexSet := Set.univ; edgeSet := Set.univ; IsLink e x y := s(x, y) = pyramidEnds e
  isLink_symm _ _ := { symm _ _ h := by rwa [Sym2.eq_swap] }
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 :=
    (Sym2.eq_iff.mp (h1.trans h2.symm)).elim (.inl ∘ And.left) (.inr ∘ And.left)
  edge_mem_iff_exists_isLink e := ⟨fun _ ↦ ⟨pyramidSrc e, pyramidTgt e, rfl⟩, fun _ ↦ trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial
/-- The vertex set of `pyramidGraph` is `Set.univ`. -/
@[simp, grind =] theorem vertexSet_pyramidGraph : V(pyramidGraph) = Set.univ := by rfl
/-- The edge set of `pyramidGraph` is `Set.univ`. -/
@[simp, grind =] theorem edgeSet_pyramidGraph : E(pyramidGraph) = Set.univ := by rfl
/-- Finite vertex-set instance for `pyramidGraph`. -/
noncomputable instance instFintypeVertexSetPyramidGraph : Fintype V(pyramidGraph) := .ofFinite _
/-- Finite edge-set instance for `pyramidGraph`. -/
noncomputable instance instFintypeEdgeSetPyramidGraph : Fintype E(pyramidGraph) := .ofFinite _
/-- `pyramidGraph` is loopless. -/
instance instLooplessPyramidGraph : pyramidGraph.Loopless where
  not_isLoopAt := by change ∀ (e : Fin 8) (x : Fin 5), s(x, x) ≠ pyramidEnds e; decide
/-- `pyramidGraph` is simple (loopless with no parallel edges). -/
instance instSimplePyramidGraph : pyramidGraph.Simple where
  eq_of_isLink := by
    change ∀ (e f : Fin 8) (x y : Fin 5),
      s(x, y) = pyramidEnds e → s(x, y) = pyramidEnds f → e = f; decide
private theorem pyramidGraph_inc_iff (e : Fin 8) (x : Fin 5) :
    pyramidGraph.Inc e x ↔ x ∈ pyramidEnds e :=
  ⟨fun ⟨y, h⟩ ↦ h ▸ Sym2.mem_mk_left x y,
    fun hx ↦ let ⟨y, hy⟩ := Sym2.mem_iff_exists.mp hx; ⟨y, hy.symm⟩⟩
private theorem pyramidGraph_degree_eq_card (x : Fin 5) :
    pyramidGraph.degree x = (Finset.univ.filter fun e : Fin 8 ↦ x ∈ pyramidEnds e).card := by
  rw [degree_eq_incidenceCount, incidenceCount_def, ← Set.ncard_coe_finset]
  exact congrArg Set.ncard (Set.ext fun _ ↦ by simp [pyramidGraph_inc_iff])
/-- Each lateral-face vertex `0, 1, 2, 3` of `pyramidGraph` has degree `3`. -/
theorem pyramidGraph_degree_lateral {i : Fin 5} (hi : i.1 < 4) : pyramidGraph.degree i = 3 := by
  rw [pyramidGraph_degree_eq_card]; revert hi; revert i; decide
/-- The square-base vertex `4` of `pyramidGraph` has degree `4`. -/
theorem pyramidGraph_degree_base : pyramidGraph.degree 4 = 4 := by
  rw [pyramidGraph_degree_eq_card]; decide
private def pyramidSkeletonEnds : Fin 8 → Sym2 (Fin 5)
  | 0 => s(0, 1) | 1 => s(1, 2) | 2 => s(2, 3) | 3 => s(3, 0)
  | 4 => s(0, 4) | 5 => s(1, 4) | 6 => s(2, 4) | 7 => s(3, 4)
/-- The 1-skeleton multigraph of the 3D square-base pyramid on `Fin 5` and `Fin 8`. -/
def pyramidSkeletonGraph : Graph (Fin 5) (Fin 8) where
  vertexSet := Set.univ; edgeSet := Set.univ; IsLink e x y := s(x, y) = pyramidSkeletonEnds e
  isLink_symm _ _ := { symm _ _ h := by rwa [Sym2.eq_swap] }
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 :=
    (Sym2.eq_iff.mp (h1.trans h2.symm)).elim (.inl ∘ And.left) (.inr ∘ And.left)
  edge_mem_iff_exists_isLink e := ⟨fun _ ↦ by
      obtain ⟨x, y⟩ := pyramidSkeletonEnds e; exact ⟨x, y, rfl⟩, fun _ ↦ trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial
private def pyramidDualEdgeEquiv : Fin 8 ≃ Fin 8 :=
  { toFun := fun e ↦ ⟨(e.1 + 4) % 8, Nat.mod_lt _ (by decide)⟩
    invFun := fun e ↦ ⟨(e.1 + 4) % 8, Nat.mod_lt _ (by decide)⟩
    left_inv := by decide, right_inv := by decide }
/-- Cellular self-duality isomorphism `pyramidGraph ≃ pyramidSkeletonGraph`. -/
def pyramidDualIso : pyramidGraph.Iso pyramidSkeletonGraph where
  vertexEquiv := Equiv.refl _
  edgeEquiv := { toFun := fun e ↦ ⟨pyramidDualEdgeEquiv e.1, trivial⟩
                 invFun := fun e ↦ ⟨pyramidDualEdgeEquiv.symm e.1, trivial⟩
                 left_inv := fun e ↦ Subtype.ext (pyramidDualEdgeEquiv.left_inv e.1)
                 right_inv := fun e ↦ Subtype.ext (pyramidDualEdgeEquiv.right_inv e.1) }
  map_isLink_iff := by
    have hEq : ∀ d, pyramidSkeletonEnds (pyramidDualEdgeEquiv d) = pyramidEnds d := by decide
    intro ⟨e, _⟩ ⟨x, _⟩ ⟨y, _⟩
    change s(x, y) = pyramidSkeletonEnds (pyramidDualEdgeEquiv e) ↔ s(x, y) = pyramidEnds e
    rw [hEq e]
/-- Vertex bijection `Fin 5 ≃ Option (Fin 4)` mapping lateral-face nodes `0, 1, 2, 3` to the rim
of `SimpleGraph.wheelGraph 4` and the square-base node `4` to the central hub `none`. -/
def pyramidToWheel : Fin 5 ≃ Option (Fin 4) where
  toFun x := if h : x.1 < 4 then some ⟨x.1, h⟩ else none
  invFun
    | none => 4
    | some i => i.castSucc
  left_inv x := by fin_cases x <;> rfl
  right_inv o := by
    rcases o with _ | i
    · rfl
    · fin_cases i <;> rfl
private lemma pyramidEnds_injective : Function.Injective pyramidEnds := by decide
private lemma pyramidEdge_adj_wheel (e : Fin 8) :
    (SimpleGraph.wheelGraph 4).Adj
      (pyramidToWheel (pyramidSrc e)) (pyramidToWheel (pyramidTgt e)) := by
  revert e; decide
private lemma exists_pyramidEdge_of_wheel_adj {u w : Fin 5}
    (h : (SimpleGraph.wheelGraph 4).Adj (pyramidToWheel u) (pyramidToWheel w)) :
    ∃ e : Fin 8, s(u, w) = pyramidEnds e := by
  revert u w h; decide
/-- Explicit multigraph isomorphism between `pyramidGraph` and the canonical wheel graph
`Graph.ofSimpleGraph (SimpleGraph.wheelGraph 4)`. -/
noncomputable def pyramidGraphIsoWheel :
    pyramidGraph.Iso (Graph.ofSimpleGraph (SimpleGraph.wheelGraph 4)) := by
  have hpw (v : Option (Fin 4)) : pyramidToWheel (pyramidToWheel.symm v) = v :=
    pyramidToWheel.right_inv v
  have hinj : Function.Injective pyramidToWheel := pyramidToWheel.injective
  let f : E(pyramidGraph) → E(Graph.ofSimpleGraph (SimpleGraph.wheelGraph 4)) := fun e ↦
    ⟨Sym2.map pyramidToWheel (pyramidEnds e.1), pyramidEdge_adj_wheel e.1⟩
  have hf_inj : Function.Injective f := fun _ _ h ↦
    Subtype.ext <| pyramidEnds_injective (Sym2.map.injective hinj (congrArg Subtype.val h))
  have hf_surj : Function.Surjective f := by
    rintro ⟨z, hz⟩; refine Sym2.ind (fun x y hxy ↦ ?_) z hz
    have hadj : (SimpleGraph.wheelGraph 4).Adj x y := hxy
    rw [← hpw x, ← hpw y] at hadj
    obtain ⟨e, he⟩ := exists_pyramidEdge_of_wheel_adj hadj
    refine ⟨⟨e, trivial⟩, Subtype.ext ?_⟩
    change Sym2.map pyramidToWheel (pyramidEnds e) = s(x, y)
    rw [← he]; exact congrArg₂ (fun a b ↦ s(a, b)) (hpw x) (hpw y)
  refine { vertexEquiv := (Equiv.Set.univ (Fin 5)).trans
             (pyramidToWheel.trans (Equiv.Set.univ (Option (Fin 4))).symm)
           edgeEquiv := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
           map_isLink_iff := fun e x y ↦ ?_ }
  change (Sym2.map pyramidToWheel (pyramidEnds e.1) = Sym2.map pyramidToWheel s(x.1, y.1) ∧
      Sym2.map pyramidToWheel (pyramidEnds e.1) ∈ (SimpleGraph.wheelGraph 4).edgeSet) ↔
    s(x.1, y.1) = pyramidEnds e.1
  rw [(Sym2.map.injective hinj).eq_iff, eq_comm]; exact ⟨And.left, fun h ↦ ⟨h, (f e).2⟩⟩
/-- Edge-weight map on `pyramidGraph` assigning `Y` to base links `0..3` and `Wt` to `4..7`. -/
def pyramidEdgeWeight (Y Wt : ℂ) (e : E(pyramidGraph)) : ℂ := if e.1.1 < 4 then Y else Wt
/-- Definitional unfolding of `pyramidEdgeWeight`. -/
theorem pyramidEdgeWeight_def (Y Wt : ℂ) :
    pyramidEdgeWeight Y Wt = fun e ↦ if e.1.1 < 4 then Y else Wt := by rfl
/-- Pointwise evaluation of `pyramidEdgeWeight`. -/
@[simp, grind =] theorem pyramidEdgeWeight_apply (Y Wt : ℂ) (e : E(pyramidGraph)) :
    pyramidEdgeWeight Y Wt e = if e.1.1 < 4 then Y else Wt := by rfl
/-- Compact loop polynomial of the pyramidal graph in terms of `(Y, Wt)`. -/
def pyramidLoopPoly (Y Wt : ℂ) : ℂ :=
  1 + Wt ^ 4 + 4 * Wt * Y ^ 2 * (1 + Wt ^ 2) + 2 * Wt ^ 2 * Y ^ 2 * (2 + Y ^ 2)
/-- Definitional unfolding of `pyramidLoopPoly`. -/
theorem pyramidLoopPoly_def (Y Wt : ℂ) : pyramidLoopPoly Y Wt =
    1 + Wt ^ 4 + 4 * Wt * Y ^ 2 * (1 + Wt ^ 2) + 2 * Wt ^ 2 * Y ^ 2 * (2 + Y ^ 2) := by rfl
private def fin5BoolFun (b : Bool × Bool × Bool × Bool × Bool) : Fin 5 → Bool
  | 0 => b.1 | 1 => b.2.1 | 2 => b.2.2.1 | 3 => b.2.2.2.1 | 4 => b.2.2.2.2
private def fin5BoolEquiv : (Bool × Bool × Bool × Bool × Bool) ≃ (Fin 5 → Bool) :=
  { toFun := fin5BoolFun, invFun := fun σ ↦ (σ 0, σ 1, σ 2, σ 3, σ 4)
    left_inv := fun _ ↦ rfl, right_inv := fun σ ↦ by funext i; fin_cases i <;> rfl }
/-- Exact evaluation of `loopPolynomial pyramidGraph` to `pyramidLoopPoly`. -/
theorem loopPolynomial_pyramidGraph (Y Wt : ℂ) :
    loopPolynomial pyramidGraph (pyramidEdgeWeight Y Wt) = pyramidLoopPoly Y Wt := by
  let w : Fin 8 → ℂ := fun i ↦ if i.1 < 4 then Y else Wt
  let F (σ : Fin 5 → Bool) : ℂ := ∏ e : Fin 8, (1 + w e *
    ((ProbabilityTheory.isingSpin (σ (pyramidSrc e)) : ℂ) *
      (ProbabilityTheory.isingSpin (σ (pyramidTgt e)) : ℂ)))
  change loopPolynomial pyramidGraph (fun e : E(pyramidGraph) ↦ w e.1) = pyramidLoopPoly Y Wt
  rw [loopPolynomial_eq_inv_two_pow_sum_univ pyramidGraph vertexSet_pyramidGraph
    edgeSet_pyramidGraph pyramidSrc pyramidTgt (fun _ ↦ rfl) w, Fintype.card_fin]
  refine Eq.trans (b := (2 ^ 5 : ℂ)⁻¹ *
    ∑ b : Bool × Bool × Bool × Bool × Bool, F (fin5BoolFun b)) ?_ ?_
  · congr 1; convert Fintype.sum_equiv fin5BoolEquiv.symm F (fun b ↦ F (fin5BoolFun b))
      fun σ ↦ congrArg F (fin5BoolEquiv.apply_symm_apply σ).symm
  · dsimp only [F]; simp only [Fin.prod_univ_eight, Fintype.sum_prod_type, Fintype.sum_bool]
    dsimp only [w, fin5BoolFun, pyramidSrc, pyramidTgt, Fin.isValue]
    simp only [ProbabilityTheory.isingSpin_false, ProbabilityTheory.isingSpin_true,
      Complex.ofReal_neg, Complex.ofReal_one]; norm_num [pyramidLoopPoly_def]; ring

/-! ### 2. Planar Inscribed Square and 3D Square-Base Pyramid Geometry -/
private lemma sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
private lemma sqrt_eight : Real.sqrt 8 = 2 * Real.sqrt 2 := by
  rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
private lemma sqrt2_gt_one : (1 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
private lemma sqrt2_ne_zero : Real.sqrt 2 ≠ 0 := by positivity
private lemma csqrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
private lemma csqrt2_pow3 : (Real.sqrt 2 : ℂ) ^ 3 = 2 * (Real.sqrt 2 : ℂ) := by
  linear_combination (Real.sqrt 2 : ℂ) * csqrt2_sq
private lemma csqrt2_pow4 : (Real.sqrt 2 : ℂ) ^ 4 = 4 := by
  linear_combination ((Real.sqrt 2 : ℂ) ^ 2 + 2) * csqrt2_sq
private lemma csqrt2_pow5 : (Real.sqrt 2 : ℂ) ^ 5 = 4 * (Real.sqrt 2 : ℂ) := by
  linear_combination (Real.sqrt 2 : ℂ) * csqrt2_pow4
private lemma csqrt2_ne_zero : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr sqrt2_ne_zero
private lemma csqrt_h2_ne (h : ℝ) : (Real.sqrt (h ^ 2 + 1) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
private lemma two_add_csqrt2_ne : (2 : ℂ) + (Real.sqrt 2 : ℂ) ≠ 0 := by
  exact_mod_cast (by positivity : 2 + Real.sqrt 2 ≠ 0)
private lemma norm_pyrBase_eq : Real.sqrt (0 ^ 2 + 0 ^ 2 + (-2 : ℝ) ^ 2) = 2 := by
  norm_num [sqrt_four]
private lemma norm_pyrLat_eq (h : ℝ) :
    Real.sqrt (0 ^ 2 + (-h) ^ 2 + 1 ^ 2) = Real.sqrt (h ^ 2 + 1) := congrArg Real.sqrt (by ring)
private lemma I_pow3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
private lemma I_pow4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
private def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]
private lemma vec2_sub (x₁ y₁ x₂ y₂ : ℝ) :
    vec2 x₁ y₁ - vec2 x₂ y₂ = vec2 (x₁ - x₂) (y₁ - y₂) := by ext i; fin_cases i <;> rfl
private lemma inner_vec2 (x₁ y₁ x₂ y₂ : ℝ) : ⟪vec2 x₁ y₁, vec2 x₂ y₂⟫_ℝ = x₁ * x₂ + y₁ * y₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [vec2, mul_comm]
private lemma norm_vec2 (x y : ℝ) : ‖vec2 x y‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [vec2]
/-- First planar corner `(-1, -1)` of the side-`2` square base in `EuclideanSpace ℝ (Fin 2)`. -/
def pyrPlanarBase0 : EuclideanSpace ℝ (Fin 2) := vec2 (-1) (-1)
/-- Second planar corner `(1, -1)` of the square base. -/
def pyrPlanarBase1 : EuclideanSpace ℝ (Fin 2) := vec2 1 (-1)
/-- Third planar corner `(1, 1)` of the square base. -/
def pyrPlanarBase2 : EuclideanSpace ℝ (Fin 2) := vec2 1 1
/-- Fourth planar corner `(-1, 1)` of the square base. -/
def pyrPlanarBase3 : EuclideanSpace ℝ (Fin 2) := vec2 (-1) 1
/-- Circumscribed planar circle of center `0` and radius `√2` around the square base. -/
noncomputable def pyrBaseCircle : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) :=
  ⟨0, Real.sqrt 2⟩
/-- Definitional unfolding of `pyrBaseCircle`. -/
theorem pyrBaseCircle_def :
    pyrBaseCircle = (⟨0, Real.sqrt 2⟩ : EuclideanGeometry.Sphere _) := by rfl
/-- All four planar square vertices lie on `pyrBaseCircle`. -/
theorem pyrPlanarBase_mem_pyrBaseCircle :
    pyrPlanarBase0 ∈ pyrBaseCircle ∧ pyrPlanarBase1 ∈ pyrBaseCircle ∧
      pyrPlanarBase2 ∈ pyrBaseCircle ∧ pyrPlanarBase3 ∈ pyrBaseCircle := by
  simp only [pyrBaseCircle_def, EuclideanGeometry.mem_sphere, dist_zero_right, pyrPlanarBase0,
    pyrPlanarBase1, pyrPlanarBase2, pyrPlanarBase3, norm_vec2]; norm_num
/-- Central angle `π / 2` subtended by a side of the planar square in `pyrBaseCircle`. -/
theorem angle_pyrPlanarBase0_center_pyrPlanarBase1 :
    ∠ pyrPlanarBase0 pyrBaseCircle.center pyrPlanarBase1 = Real.pi / 2 := by
  rw [pyrBaseCircle_def, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, sub_zero, sub_zero,
    ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two, pyrPlanarBase0, pyrPlanarBase1,
    inner_vec2]; norm_num
/-- Inscribed diagonal angle `π / 4` subtended by the square base edge in `pyrBaseCircle`. -/
theorem angle_pyrPlanarBase0_pyrPlanarBase3_pyrPlanarBase1 :
    ∠ pyrPlanarBase0 pyrPlanarBase3 pyrPlanarBase1 = Real.pi / 4 := by
  have hcos : Real.cos (∠ pyrPlanarBase0 pyrPlanarBase3 pyrPlanarBase1) =
      Real.cos (Real.pi / 4) := by
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, InnerProductGeometry.cos_angle,
      pyrPlanarBase0, pyrPlanarBase3, pyrPlanarBase1, vec2_sub, vec2_sub, inner_vec2, norm_vec2,
      norm_vec2, Real.cos_pi_div_four]; norm_num [sqrt_four, sqrt_eight]
    field_simp [sqrt2_ne_zero]; linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.injOn_cos
    ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ hcos
/-- Exact half-angle tangent `tan (π / 8) = √2 - 1`. -/
theorem tan_pi_div_eight : Real.tan (Real.pi / 8) = Real.sqrt 2 - 1 := by
  have hc8 : Real.cos (Real.pi / 8) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne'
  have hid : Real.sin (2 * (Real.pi / 8)) / (1 + Real.cos (2 * (Real.pi / 8))) =
      Real.tan (Real.pi / 8) := by
    rw [Real.sin_two_mul, Real.cos_two_mul, Real.tan_eq_sin_div_cos]; field_simp [hc8]; ring
  rw [← hid, show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.sin_pi_div_four,
    Real.cos_pi_div_four, div_eq_iff (by positivity)]
  linear_combination -(1 / 2 : ℝ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
/-- First 3D corner `(-1, -1, 0)` of the square base of side length `2`. -/
def pyrBase0 : EuclideanSpace ℝ (Fin 3) := vec3 (-1) (-1) 0
/-- Second 3D corner `(1, -1, 0)` of the square base of side length `2`. -/
def pyrBase1 : EuclideanSpace ℝ (Fin 3) := vec3 1 (-1) 0
/-- Third 3D corner `(1, 1, 0)` of the square base of side length `2`. -/
def pyrBase2 : EuclideanSpace ℝ (Fin 3) := vec3 1 1 0
/-- Fourth 3D corner `(-1, 1, 0)` of the square base of side length `2`. -/
def pyrBase3 : EuclideanSpace ℝ (Fin 3) := vec3 (-1) 1 0
/-- Summit vertex `(0, 0, h)` centered at height `h` above the square base. -/
def pyrSummit (h : ℝ) : EuclideanSpace ℝ (Fin 3) := vec3 0 0 h
/-- Definitional unfoldings of the four 3D square-base corners. -/
theorem pyrBase_defs : pyrBase0 = vec3 (-1) (-1) 0 ∧ pyrBase1 = vec3 1 (-1) 0 ∧
    pyrBase2 = vec3 1 1 0 ∧ pyrBase3 = vec3 (-1) 1 0 := by exact ⟨rfl, rfl, rfl, rfl⟩
/-- Definitional unfolding of `pyrSummit`. -/
theorem pyrSummit_def (h : ℝ) : pyrSummit h = vec3 0 0 h := by rfl
/-- Each side of the 3D square base has Euclidean length `2`. -/
theorem dist_pyrBase_edges : dist pyrBase0 pyrBase1 = 2 ∧ dist pyrBase1 pyrBase2 = 2 ∧
    dist pyrBase2 pyrBase3 = 2 ∧ dist pyrBase3 pyrBase0 = 2 := by
  simp only [pyrBase_defs.1, pyrBase_defs.2.1, pyrBase_defs.2.2.1, pyrBase_defs.2.2.2,
    dist_vec3]; norm_num [sqrt_four]
/-- Each lateral edge from a base corner to `pyrSummit h` has length `√(h² + 2)`. -/
theorem dist_pyrLateral_edges (h : ℝ) :
    dist pyrBase0 (pyrSummit h) = Real.sqrt (h ^ 2 + 2) ∧
      dist pyrBase1 (pyrSummit h) = Real.sqrt (h ^ 2 + 2) ∧
      dist pyrBase2 (pyrSummit h) = Real.sqrt (h ^ 2 + 2) ∧
      dist pyrBase3 (pyrSummit h) = Real.sqrt (h ^ 2 + 2) := by
  simp only [pyrBase_defs.1, pyrBase_defs.2.1, pyrBase_defs.2.2.1, pyrBase_defs.2.2.2,
    pyrSummit_def, dist_vec3]; refine ⟨?_, ?_, ?_, ?_⟩ <;> exact congrArg Real.sqrt (by ring)
/-- Outward normal `vec3 0 (-h) 1` of lateral face `(pyrBase0, pyrBase1, pyrSummit h)`. -/
theorem triangleNormal_pyrLateral0 (h : ℝ) :
    triangleNormal pyrBase0 pyrBase1 (pyrSummit h) = vec3 0 (-h) 1 := by
  rw [pyrBase_defs.1, pyrBase_defs.2.1, pyrSummit_def, triangleNormal_vec3, vec3_inj]
  exact ⟨by ring, by ring, by ring⟩
/-- Outward normal `vec3 h 0 1` of lateral face `(pyrBase1, pyrBase2, pyrSummit h)`. -/
theorem triangleNormal_pyrLateral1 (h : ℝ) :
    triangleNormal pyrBase1 pyrBase2 (pyrSummit h) = vec3 h 0 1 := by
  rw [pyrBase_defs.2.1, pyrBase_defs.2.2.1, pyrSummit_def, triangleNormal_vec3, vec3_inj]
  exact ⟨by ring, by ring, by ring⟩
/-- Outward normal `vec3 0 0 (-2)` of triangulated base face `(pyrBase1, pyrBase0, pyrBase3)`. -/
theorem triangleNormal_pyrBase : triangleNormal pyrBase1 pyrBase0 pyrBase3 = vec3 0 0 (-2) := by
  rw [pyrBase_defs.2.1, pyrBase_defs.1, pyrBase_defs.2.2.2, triangleNormal_vec3, vec3_inj]; norm_num
/-- Outward orientation of `(pyrBase0, pyrBase1, pyrSummit h)` at summit and base for `0 < h`. -/
theorem inner_triangleNormal_pyrLateral0_pos {h : ℝ} (hh : 0 < h) :
    0 < ⟪triangleNormal pyrBase0 pyrBase1 (pyrSummit h), pyrSummit h⟫_ℝ ∧
      0 < ⟪triangleNormal pyrBase0 pyrBase1 (pyrSummit h), pyrBase0⟫_ℝ := by
  rw [triangleNormal_pyrLateral0, pyrSummit_def, pyrBase_defs.1, inner_vec3, inner_vec3]
  exact ⟨by linarith, by linarith⟩
private lemma not_collinear_pyrLateral0 (h : ℝ) :
    ¬Collinear ℝ ({pyrBase0, pyrBase1, pyrSummit h} : Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [← triangleNormal_ne_zero_iff, triangleNormal_pyrLateral0, ne_eq, vec3_eq_zero_iff]; norm_num
private lemma not_collinear_pyrSummit0 (h : ℝ) :
    ¬Collinear ℝ ({pyrSummit h, pyrBase0, pyrBase1} : Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [show ({pyrSummit h, pyrBase0, pyrBase1} : Set _) = {pyrBase0, pyrBase1, pyrSummit h}
    by ext; simp; tauto]; exact not_collinear_pyrLateral0 h
private lemma not_collinear_pyrLateral1 (h : ℝ) :
    ¬Collinear ℝ ({pyrBase1, pyrBase2, pyrSummit h} : Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [← triangleNormal_ne_zero_iff, triangleNormal_pyrLateral1, ne_eq, vec3_eq_zero_iff]; norm_num
private lemma not_collinear_pyrBase :
    ¬Collinear ℝ ({pyrBase1, pyrBase0, pyrBase3} : Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [← triangleNormal_ne_zero_iff, triangleNormal_pyrBase, ne_eq, vec3_eq_zero_iff]; norm_num
/-- Half-angle tangent of the summit planar angle `φ = ∠ pyrBase0 (pyrSummit h) pyrBase1`. -/
theorem tan_half_pyrSummitAngle (h : ℝ) :
    Real.tan (∠ pyrBase0 (pyrSummit h) pyrBase1 / 2) = 1 / Real.sqrt (h ^ 2 + 1) := by
  rw [tan_half_angle_eq_sqrt_side_lengths (not_collinear_pyrSummit0 h),
    dist_comm (pyrSummit h) pyrBase0, dist_comm (pyrSummit h) pyrBase1,
    (dist_pyrLateral_edges h).1, (dist_pyrLateral_edges h).2.1, dist_pyrBase_edges.1]
  have hden : (Real.sqrt (h ^ 2 + 2) + Real.sqrt (h ^ 2 + 2)) ^ 2 - 2 ^ 2 = 4 * (h ^ 2 + 1) := by
    linear_combination 4 * Real.sq_sqrt (by positivity : 0 ≤ h ^ 2 + 2)
  rw [show (2 ^ 2 - (Real.sqrt (h ^ 2 + 2) - Real.sqrt (h ^ 2 + 2)) ^ 2) /
      ((Real.sqrt (h ^ 2 + 2) + Real.sqrt (h ^ 2 + 2)) ^ 2 - 2 ^ 2) = (h ^ 2 + 1)⁻¹ by
    rw [hden]; field_simp [(by positivity : 0 < h ^ 2 + 1).ne']; ring, Real.sqrt_inv, one_div]
private lemma half_tan_isosceles_aux (h : ℝ) :
    Real.sqrt ((Real.sqrt (h ^ 2 + 2) ^ 2 - (2 - Real.sqrt (h ^ 2 + 2)) ^ 2) /
      ((2 + Real.sqrt (h ^ 2 + 2)) ^ 2 - Real.sqrt (h ^ 2 + 2) ^ 2)) =
      (Real.sqrt (h ^ 2 + 2) - 1) / Real.sqrt (h ^ 2 + 1) := by
  set u := Real.sqrt (h ^ 2 + 2); have hu_sq : u ^ 2 = h ^ 2 + 2 := Real.sq_sqrt (by positivity)
  have hu_gt1 : 1 < u := Real.lt_sqrt_of_sq_lt (by linarith [sq_nonneg h])
  have hden_pos : 0 < (2 + u) ^ 2 - u ^ 2 := by linarith
  have h1_pos : 0 < h ^ 2 + 1 := by positivity
  have hrat : (u ^ 2 - (2 - u) ^ 2) / ((2 + u) ^ 2 - u ^ 2) =
      ((u - 1) / Real.sqrt (h ^ 2 + 1)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt h1_pos.le, div_eq_div_iff hden_pos.ne' h1_pos.ne']
    linear_combination -(4 * u - 4) * hu_sq
  rw [hrat, Real.sqrt_sq (div_nonneg (by linarith) (Real.sqrt_nonneg _))]
/-- Half-angle tangent of the base planar angle `φ̃ = ∠ (pyrSummit h) pyrBase0 pyrBase1`. -/
theorem tan_half_pyrBaseAngle (h : ℝ) : Real.tan (∠ (pyrSummit h) pyrBase0 pyrBase1 / 2) =
    (Real.sqrt (h ^ 2 + 2) - 1) / Real.sqrt (h ^ 2 + 1) := by
  rw [EuclideanGeometry.angle_comm _ pyrBase0 _, tan_half_angle_eq_sqrt_side_lengths
    (not_collinear_pyrLateral0 h), (dist_pyrLateral_edges h).2.1, dist_pyrBase_edges.1,
    (dist_pyrLateral_edges h).1]; exact half_tan_isosceles_aux h
private lemma tan_half_pyrBaseAngle_right (h : ℝ) :
    Real.tan (∠ (pyrSummit h) pyrBase2 pyrBase1 / 2) =
      (Real.sqrt (h ^ 2 + 2) - 1) / Real.sqrt (h ^ 2 + 1) := by
  have hnc : ¬Collinear ℝ
      ({pyrBase2, pyrBase1, pyrSummit h} : Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [show ({pyrBase2, pyrBase1, pyrSummit h} : Set _) = {pyrBase1, pyrBase2, pyrSummit h}
      by ext; simp; tauto]; exact not_collinear_pyrLateral1 h
  rw [EuclideanGeometry.angle_comm (pyrSummit h) pyrBase2 pyrBase1,
    tan_half_angle_eq_sqrt_side_lengths hnc, (dist_pyrLateral_edges h).2.1,
    dist_comm pyrBase2 pyrBase1, dist_pyrBase_edges.2.1,
    (dist_pyrLateral_edges h).2.2.1]; exact half_tan_isosceles_aux h
private lemma angle_pyrBase1_pyrBase3_pyrBase0 : ∠ pyrBase1 pyrBase3 pyrBase0 = Real.pi / 4 := by
  have hcos : Real.cos (∠ pyrBase1 pyrBase3 pyrBase0) = Real.cos (Real.pi / 4) := by
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, InnerProductGeometry.cos_angle,
      pyrBase_defs.2.1, pyrBase_defs.2.2.2, pyrBase_defs.1, vec3_sub, vec3_sub, inner_vec3,
      norm_vec3, norm_vec3, Real.cos_pi_div_four]; norm_num [sqrt_four, sqrt_eight]
    field_simp [sqrt2_ne_zero]; linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.injOn_cos
    ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ hcos
/-- Convexity triple product `4 * h` along a base edge of the pyramid. -/
theorem dihedralTripleProduct_pyrBaseEdge (h : ℝ) :
    dihedralTripleProduct pyrBase0 pyrBase1 (pyrSummit h) pyrBase3 = 4 * h := by
  rw [dihedralTripleProduct_def, triangleNormal_pyrLateral0, triangleNormal_pyrBase,
    pyrBase_defs.2.1, pyrBase_defs.1, vec3_sub, cross3_vec3, inner_vec3]; ring
/-- For `0 ≤ h`, the base-edge dihedral triple product is nonnegative. -/
theorem dihedralTripleProduct_pyrBaseEdge_nonneg {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ dihedralTripleProduct pyrBase0 pyrBase1 (pyrSummit h) pyrBase3 := by
  rw [dihedralTripleProduct_pyrBaseEdge]; linarith
/-- Cosine `-1 / √(h² + 1)` of the dihedral angle around a base edge. -/
theorem cos_signedDihedralAngle_pyrBaseEdge (h : ℝ) :
    Real.cos (signedDihedralAngle pyrBase0 pyrBase1 (pyrSummit h) pyrBase3) =
      -1 / Real.sqrt (h ^ 2 + 1) := by
  rw [cos_signedDihedralAngle, triangleNormal_pyrLateral0, triangleNormal_pyrBase, inner_vec3,
    norm_vec3, norm_vec3, norm_pyrBase_eq, norm_pyrLat_eq]
  field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < h ^ 2 + 1)).ne']; ring
/-- Full-angle complex phase `(-1 + i h) / √(h² + 1)` of the base-edge dihedral angle. -/
theorem exp_I_signedDihedralAngle_pyrBaseEdge (h : ℝ) :
    Complex.exp (Complex.I * (signedDihedralAngle pyrBase0 pyrBase1 (pyrSummit h) pyrBase3 : ℂ)) =
      (-1 + Complex.I * (h : ℂ)) / (Real.sqrt (h ^ 2 + 1) : ℂ) := by
  rw [exp_I_signedDihedralAngle (triangleNormal_ne_zero_iff.mpr (not_collinear_pyrLateral0 h))
      (triangleNormal_ne_zero_iff.mpr not_collinear_pyrBase),
    dihedralTripleProduct_pyrBaseEdge, triangleNormal_pyrLateral0, triangleNormal_pyrBase,
    inner_vec3, norm_vec3, norm_vec3, ← dist_eq_norm, dist_comm pyrBase1 pyrBase0,
    dist_pyrBase_edges.1, norm_pyrBase_eq, norm_pyrLat_eq]
  push_cast; field_simp [csqrt_h2_ne h]; ring
/-- Convexity triple product `h * (h² + 2)` along a summit/lateral edge of the pyramid. -/
theorem dihedralTripleProduct_pyrSummitEdge (h : ℝ) :
    dihedralTripleProduct pyrBase1 (pyrSummit h) pyrBase0 pyrBase2 = h * (h ^ 2 + 2) := by
  rw [dihedralTripleProduct_def, triangleNormal_perm_BCA pyrBase0 pyrBase1 (pyrSummit h),
    triangleNormal_pyrLateral0, triangleNormal_perm_CAB pyrBase1 pyrBase2 (pyrSummit h),
    triangleNormal_pyrLateral1, pyrSummit_def, pyrBase_defs.2.1, vec3_sub, cross3_vec3,
    inner_vec3]; ring
/-- For `0 ≤ h`, the summit-edge dihedral triple product is nonnegative. -/
theorem dihedralTripleProduct_pyrSummitEdge_nonneg {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ dihedralTripleProduct pyrBase1 (pyrSummit h) pyrBase0 pyrBase2 := by
  rw [dihedralTripleProduct_pyrSummitEdge]; exact mul_nonneg hh (by positivity)
/-- Cosine `1 / (h² + 1)` of the dihedral angle around a summit/lateral edge. -/
theorem cos_signedDihedralAngle_pyrSummitEdge (h : ℝ) :
    Real.cos (signedDihedralAngle pyrBase1 (pyrSummit h) pyrBase0 pyrBase2) = 1 / (h ^ 2 + 1) := by
  rw [cos_signedDihedralAngle, triangleNormal_perm_BCA pyrBase0 pyrBase1 (pyrSummit h),
    triangleNormal_pyrLateral0, triangleNormal_perm_CAB pyrBase1 pyrBase2 (pyrSummit h),
    triangleNormal_pyrLateral1, inner_vec3, norm_vec3, norm_vec3, norm_pyrLat_eq,
    show Real.sqrt (h ^ 2 + 0 ^ 2 + 1 ^ 2) = Real.sqrt (h ^ 2 + 1)
      from congrArg Real.sqrt (by ring), Real.mul_self_sqrt (by positivity)]; ring
/-- Half-angle complex phase `(√(h² + 2) + i h) / √(2 (h² + 1))` of the summit dihedral angle. -/
theorem exp_I_half_signedDihedralAngle_pyrSummitEdge (h : ℝ) :
    Complex.exp (Complex.I *
        ((signedDihedralAngle pyrBase1 (pyrSummit h) pyrBase0 pyrBase2 / 2 : ℝ) : ℂ)) =
      ((Real.sqrt (h ^ 2 + 2) : ℂ) + Complex.I * (h : ℂ)) / (Real.sqrt (2 * (h ^ 2 + 1)) : ℂ) := by
  have hcos_u : Real.cos (unsignedDihedralAngle pyrBase1 (pyrSummit h) pyrBase0 pyrBase2) =
      1 / (h ^ 2 + 1) := by
    have hc := cos_signedDihedralAngle_pyrSummitEdge h
    rw [signedDihedralAngle_def] at hc; split_ifs at hc; exacts [hc, by rwa [Real.cos_neg] at hc]
  have h1 : 0 < h ^ 2 + 1 := by positivity
  rw [exp_I_half_signedDihedralAngle, dihedralTripleProduct_pyrSummitEdge, hcos_u,
    show (1 + 1 / (h ^ 2 + 1)) / 2 = (h ^ 2 + 2) / (2 * (h ^ 2 + 1)) by field_simp [h1.ne']; ring,
    show (1 - 1 / (h ^ 2 + 1)) / 2 = h ^ 2 / (2 * (h ^ 2 + 1)) by field_simp [h1.ne']; ring,
    Real.sqrt_div (by positivity), Real.sqrt_div (sq_nonneg h), Real.sqrt_sq_eq_abs]
  have hsgn : (if 0 ≤ h * (h ^ 2 + 2) then (1 : ℝ) else -1) *
      (|h| / Real.sqrt (2 * (h ^ 2 + 1))) = h / Real.sqrt (2 * (h ^ 2 + 1)) := by
    split_ifs with hh'
    · rw [abs_of_nonneg (nonneg_of_mul_nonneg_left hh' (by positivity)), one_mul]
    · rw [abs_of_neg (lt_of_not_ge fun hge ↦ hh' (mul_nonneg hge (by positivity)))]; ring
  have hdC : (Real.sqrt (2 * (h ^ 2 + 1)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [hsgn]; push_cast; field_simp [hdC]
/-- Geometric Ising coupling on a base edge of the 3D square-base pyramid of height `h`. -/
noncomputable def pyramidBaseCoupling (h : ℝ) : ℂ :=
  edgeGeometricCoupling pyrBase0 pyrBase1 (pyrSummit h) pyrBase3
/-- Definitional unfolding of `pyramidBaseCoupling`. -/
theorem pyramidBaseCoupling_def (h : ℝ) : pyramidBaseCoupling h =
    edgeGeometricCoupling pyrBase0 pyrBase1 (pyrSummit h) pyrBase3 := by rfl
/-- Equivalence of `pyramidBaseCoupling h` with `circlePatternCoupling` on `pyrBaseCircle`. -/
theorem pyramidBaseCoupling_eq_circlePatternCoupling (h : ℝ) : pyramidBaseCoupling h =
    circlePatternCoupling (signedDihedralAngle pyrBase0 pyrBase1 (pyrSummit h) pyrBase3)
      (2 * ∠ pyrBase0 (pyrSummit h) pyrBase1)
      (∠ pyrPlanarBase0 pyrBaseCircle.center pyrPlanarBase1) := by
  rw [pyramidBaseCoupling_def, edgeGeometricCoupling_def]; refine
    geometricCoupling_eq_circlePatternCoupling (by ring) ?_
  rw [angle_pyrBase1_pyrBase3_pyrBase0, angle_pyrPlanarBase0_center_pyrPlanarBase1]; ring
/-- Geometric Ising coupling on a summit/lateral edge of the 3D square-base pyramid. -/
noncomputable def pyramidSummitCoupling (h : ℝ) : ℂ :=
  edgeGeometricCoupling pyrBase1 (pyrSummit h) pyrBase0 pyrBase2
/-- Definitional unfolding of `pyramidSummitCoupling`. -/
theorem pyramidSummitCoupling_def (h : ℝ) : pyramidSummitCoupling h =
    edgeGeometricCoupling pyrBase1 (pyrSummit h) pyrBase0 pyrBase2 := by rfl
/-- On convex pyramids (`0 ≤ h`), both couplings coincide with `unsignedDihedralAngle` couplings. -/
theorem pyramidCouplings_eq_unsignedDihedralAngle_of_nonneg {h : ℝ} (hh : 0 ≤ h) :
    pyramidBaseCoupling h =
        geometricCoupling (unsignedDihedralAngle pyrBase0 pyrBase1 (pyrSummit h) pyrBase3)
          (∠ pyrBase0 (pyrSummit h) pyrBase1) (∠ pyrBase1 pyrBase3 pyrBase0) ∧
      pyramidSummitCoupling h =
        geometricCoupling (unsignedDihedralAngle pyrBase1 (pyrSummit h) pyrBase0 pyrBase2)
          (∠ pyrBase1 pyrBase0 (pyrSummit h)) (∠ (pyrSummit h) pyrBase2 pyrBase1) :=
  ⟨by rw [pyramidBaseCoupling_def, edgeGeometricCoupling_def,
        signedDihedralAngle_of_nonneg (dihedralTripleProduct_pyrBaseEdge_nonneg hh)],
   by rw [pyramidSummitCoupling_def, edgeGeometricCoupling_def,
        signedDihedralAngle_of_nonneg (dihedralTripleProduct_pyrSummitEdge_nonneg hh)]⟩
/-- Closed-form square `((-1 + i h) * (√2 - 1)) / (h² + 1)` of `pyramidBaseCoupling h`. -/
theorem pyramidBaseCoupling_sq (h : ℝ) : pyramidBaseCoupling h ^ 2 =
    ((-1 + Complex.I * (h : ℂ)) * ((Real.sqrt 2 - 1 : ℝ) : ℂ)) / (((h ^ 2 + 1 : ℝ)) : ℂ) := by
  rw [pyramidBaseCoupling_def,
    edgeGeometricCoupling_sq (not_collinear_pyrLateral0 h) not_collinear_pyrBase,
    exp_I_signedDihedralAngle_pyrBaseEdge, tan_half_pyrSummitAngle,
    angle_pyrBase1_pyrBase3_pyrBase0, show Real.pi / 4 / 2 = Real.pi / 8 by ring, tan_pi_div_eight]
  have h1 : 0 < h ^ 2 + 1 := by positivity
  have hC : (h : ℂ) ^ 2 + 1 ≠ 0 := by exact_mod_cast h1.ne'
  push_cast; field_simp [csqrt_h2_ne h, hC]
  rw [← Complex.ofReal_pow (Real.sqrt (h ^ 2 + 1)) 2, Real.sq_sqrt h1.le]; push_cast; ring
/-- Closed-form algebraic expression for `pyramidSummitCoupling h`. -/
theorem pyramidSummitCoupling_eq (h : ℝ) : pyramidSummitCoupling h =
    (((Real.sqrt (h ^ 2 + 2) : ℂ) + Complex.I * (h : ℂ)) *
        (((Real.sqrt (h ^ 2 + 2) - 1 : ℝ) : ℂ))) / ((((h ^ 2 + 1) * Real.sqrt 2 : ℝ)) : ℂ) := by
  rw [pyramidSummitCoupling_def, edgeGeometricCoupling_def, geometricCoupling_def,
    exp_I_half_signedDihedralAngle_pyrSummitEdge, EuclideanGeometry.angle_comm pyrBase1 pyrBase0,
    tan_half_pyrBaseAngle, tan_half_pyrBaseAngle_right]
  have hu_ge1 : 1 ≤ Real.sqrt (h ^ 2 + 2) := (Real.lt_sqrt_of_sq_lt (by linarith [sq_nonneg h])).le
  rw [Real.sqrt_mul_self (div_nonneg (by linarith) (Real.sqrt_nonneg _)),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) (h ^ 2 + 1)]
  have h1 : 0 < h ^ 2 + 1 := by positivity
  have hC : (h : ℂ) ^ 2 + 1 ≠ 0 := by exact_mod_cast h1.ne'
  push_cast; field_simp [csqrt_h2_ne h, csqrt2_ne_zero, hC]
  rw [← Complex.ofReal_pow (Real.sqrt (h ^ 2 + 1)) 2, Real.sq_sqrt h1.le]; push_cast; ring

/-! ### 3. Main Zero Theorem, Flat and Asymptotic Checks, and Equilateral Pyramid -/
/-- Vanishing of `pyramidLoopPoly` on `(pyramidBaseCoupling h, pyramidSummitCoupling h)`. -/
theorem pyramidLoopPoly_geometric_eq_zero (h : ℝ) :
    pyramidLoopPoly (pyramidBaseCoupling h) (pyramidSummitCoupling h) = 0 := by
  rw [pyramidLoopPoly_def, show pyramidSummitCoupling h ^ 4 = (pyramidSummitCoupling h ^ 2) ^ 2
      by ring, pyramidBaseCoupling_sq, pyramidSummitCoupling_eq]
  generalize hu_def : (Real.sqrt (h ^ 2 + 2) : ℂ) = u; generalize hhc_def : (h : ℂ) = hc
  have hu_sq : u ^ 2 = hc ^ 2 + 2 := by
    rw [← hu_def, ← hhc_def, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
  have hd_ne : hc ^ 2 + 1 ≠ 0 := by rw [← hhc_def]; exact_mod_cast (by positivity : h ^ 2 + 1 ≠ 0)
  push_cast; rw [hu_def, hhc_def]
  have hu3 : u ^ 3 = (hc ^ 2 + 2) * u := by linear_combination u * hu_sq
  have hu4 : u ^ 4 = (hc ^ 2 + 2) ^ 2 := by linear_combination (u ^ 2 + hc ^ 2 + 2) * hu_sq
  have hYt2 : (((u + Complex.I * hc) * (u - 1)) / ((hc ^ 2 + 1) * (Real.sqrt 2 : ℂ))) ^ 2 =
      ((1 + Complex.I * hc * u) * (hc ^ 2 + 3 - 2 * u)) / (hc ^ 2 + 1) ^ 2 := by
    field_simp [hd_ne, csqrt2_ne_zero]; ring_nf
    simp only [hu4, hu3, hu_sq, csqrt2_sq, Complex.I_sq]; ring
  rw [hYt2]; field_simp [hd_ne, csqrt2_ne_zero]; ring_nf
  simp only [hu4, hu3, hu_sq, csqrt2_pow3, csqrt2_sq, I_pow3, Complex.I_sq]; ring
/-- Main geometric zero theorem for `loopPolynomial pyramidGraph` across all heights `h : ℝ`. -/
theorem loopPolynomial_pyramidGraph_geometric_eq_zero (h : ℝ) : loopPolynomial pyramidGraph
    (pyramidEdgeWeight (pyramidBaseCoupling h) (pyramidSummitCoupling h)) = 0 := by
  rw [loopPolynomial_pyramidGraph]; exact pyramidLoopPoly_geometric_eq_zero h
/-- Partition-function zero theorem on `pyramidGraph` away from `cosh (y e) = 0`. -/
theorem isingPartition_pyramidGraph_eq_zero_of_geometric (h : ℝ) (y : E(pyramidGraph) → ℂ)
    (hc : ∀ e : E(pyramidGraph), Complex.cosh (y e) ≠ 0)
    (ht : ∀ e : E(pyramidGraph), Complex.tanh (y e) =
      pyramidEdgeWeight (pyramidBaseCoupling h) (pyramidSummitCoupling h) e) :
    isingPartition pyramidGraph y = 0 := by
  rw [isingPartition_eq_zero_iff_loopPolynomial_eq_zero pyramidGraph y hc, funext ht]
  exact loopPolynomial_pyramidGraph_geometric_eq_zero h
/-- Flat-pyramid specialization `h = 0` for the squared base coupling: `(Y^(0))² = 1 - √2`. -/
theorem pyramidBaseCoupling_zero_sq : pyramidBaseCoupling 0 ^ 2 = ((1 - Real.sqrt 2 : ℝ) : ℂ) := by
  rw [pyramidBaseCoupling_sq]; push_cast; ring
/-- Flat-pyramid specialization `h = 0` for the summit coupling: `Ỹ^(0) = √2 - 1`. -/
theorem pyramidSummitCoupling_zero : pyramidSummitCoupling 0 = ((Real.sqrt 2 - 1 : ℝ) : ℂ) := by
  rw [pyramidSummitCoupling_eq]; push_cast; norm_num
/-- Explicit real-radical vanishing identity at `h = 0`. -/
theorem pyramid_zero_height_check :
    1 + (Real.sqrt 2 - 1) ^ 4 - 4 * (Real.sqrt 2 - 1) ^ 2 * (1 + (Real.sqrt 2 - 1) ^ 2) -
        2 * (Real.sqrt 2 - 1) ^ 3 * (3 - Real.sqrt 2) = 0 := by
  generalize hs_def : Real.sqrt 2 = s; have hs2 : s ^ 2 = 2 := hs_def ▸ Real.sq_sqrt (by norm_num)
  have hs4 : s ^ 4 = 4 := by linear_combination (s ^ 2 + 2) * hs2
  ring_nf; simp only [hs4, hs2]; ring
private lemma tendsto_of_sq_zero {l : Filter ℝ} {f : ℝ → ℂ}
    (h : Tendsto (fun x ↦ f x ^ 2) l (nhds 0)) : Tendsto f l (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hc := Real.continuous_sqrt.continuousAt.tendsto.comp
    (tendsto_zero_iff_norm_tendsto_zero.mp h); rw [Real.sqrt_zero] at hc
  exact hc.congr fun x ↦ by rw [Function.comp_apply, norm_pow, Real.sqrt_sq (norm_nonneg _)]
/-- As `h → +∞`, `pyramidBaseCoupling h ^ 2` tends to `0`. -/
theorem tendsto_pyramidBaseCoupling_sq_atTop :
    Tendsto (fun h : ℝ ↦ pyramidBaseCoupling h ^ 2) atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm (h : ℝ) : ‖pyramidBaseCoupling h ^ 2‖ = (Real.sqrt 2 - 1) / Real.sqrt (h ^ 2 + 1) := by
    rw [pyramidBaseCoupling_sq, norm_div, norm_mul,
      show (-1 : ℂ) + Complex.I * (h : ℂ) = ⟨-1, h⟩ by apply Complex.ext <;> simp,
      Complex.norm_def, Complex.normSq_mk, show (-1 : ℝ) * -1 + h * h = h ^ 2 + 1 by ring,
      Complex.norm_real, Real.norm_of_nonneg (by linarith [sqrt2_gt_one]),
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < h ^ 2 + 1)).ne']
    rw [Real.sq_sqrt (by positivity)]
  simp_rw [hnorm]
  have hinv : Tendsto (fun h : ℝ ↦ (Real.sqrt (h ^ 2 + 1))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp <| Real.tendsto_sqrt_atTop.comp <|
      (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
  have hmul := (tendsto_const_nhds (x := Real.sqrt 2 - 1)).mul hinv
  rw [mul_zero] at hmul; exact hmul.congr fun _ ↦ (div_eq_mul_inv _ _).symm
/-- As `h → +∞`, `pyramidBaseCoupling h` tends to `0`. -/
theorem tendsto_pyramidBaseCoupling_atTop : Tendsto pyramidBaseCoupling atTop (nhds 0) :=
  tendsto_of_sq_zero tendsto_pyramidBaseCoupling_sq_atTop
/-- As `h → -∞`, `pyramidBaseCoupling h ^ 2` tends to `0`. -/
theorem tendsto_pyramidBaseCoupling_sq_atBot :
    Tendsto (fun h : ℝ ↦ pyramidBaseCoupling h ^ 2) atBot (nhds 0) := by
  have hconj (h : ℝ) : pyramidBaseCoupling (-h) ^ 2 = star (pyramidBaseCoupling h ^ 2) := by
    rw [pyramidBaseCoupling_sq, pyramidBaseCoupling_sq]
    simp only [even_two.neg_pow, RCLike.star_def, map_div₀, map_mul, map_add, map_neg, map_one,
      Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]; ring
  have hcomp := (continuous_star.continuousAt.tendsto.comp
    tendsto_pyramidBaseCoupling_sq_atTop).comp Filter.tendsto_neg_atBot_atTop
  rw [star_zero] at hcomp; exact hcomp.congr fun h ↦ by simp [hconj]
/-- As `h → -∞`, `pyramidBaseCoupling h` tends to `0`. -/
theorem tendsto_pyramidBaseCoupling_atBot : Tendsto pyramidBaseCoupling atBot (nhds 0) :=
  tendsto_of_sq_zero tendsto_pyramidBaseCoupling_sq_atBot
/-- As `h → +∞`, `pyramidSummitCoupling h` tends to `exp (i π / 4) = (1 + i) / √2`. -/
theorem tendsto_pyramidSummitCoupling_atTop :
    Tendsto pyramidSummitCoupling atTop (nhds (Complex.exp (Complex.I * (Real.pi / 4 : ℂ)))) := by
  have hexp : Complex.exp (Complex.I * (Real.pi / 4 : ℂ)) = (1 + Complex.I) / Real.sqrt 2 := by
    rw [show Complex.I * (Real.pi / 4 : ℂ) = (((Real.pi / 4 : ℝ) : ℂ)) * Complex.I
        by push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast; rw [eq_div_iff csqrt2_ne_zero]; linear_combination ((1 + Complex.I) / 2) * csqrt2_sq
  rw [hexp]; let f : ℝ → ℂ := fun h ↦ (((Real.sqrt (1 + 2 * (h ^ 2)⁻¹) : ℂ) + Complex.I) *
      ((Real.sqrt (1 + 2 * (h ^ 2)⁻¹) - h⁻¹ : ℝ) : ℂ)) / (((1 + (h ^ 2)⁻¹) * Real.sqrt 2 : ℝ) : ℂ)
  have hcongr : f =ᶠ[atTop] pyramidSummitCoupling := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with h hh
    dsimp only [f]; rw [pyramidSummitCoupling_eq]
    have h_ne : h ≠ 0 := hh.ne'; have hC_ne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h_ne
    have hd1 : (h : ℂ) ^ 2 + 1 ≠ 0 := by exact_mod_cast (by positivity : h ^ 2 + 1 ≠ 0)
    have hd2 : 1 + ((h : ℂ) ^ 2)⁻¹ ≠ 0 := by exact_mod_cast (by positivity : 1 + (h ^ 2)⁻¹ ≠ 0)
    have hsq : Real.sqrt (h ^ 2 + 2) = Real.sqrt (1 + 2 * (h ^ 2)⁻¹) * h := by
      symm; nth_rw 2 [← Real.sqrt_sq hh.le]; rw [← Real.sqrt_mul (by positivity)]
      congr 1; field_simp [h_ne]
    rw [hsq]; push_cast; field_simp [hC_ne, csqrt2_ne_zero, hd1, hd2]
  refine Tendsto.congr' hcongr ?_
  have hinv2 : Tendsto (fun h : ℝ ↦ (h ^ 2)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have hsqrt : Tendsto (fun h : ℝ ↦ Real.sqrt (1 + 2 * (h ^ 2)⁻¹)) atTop (nhds 1) := by
    have hr := (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (2 : ℝ))).mul hinv2); rw [mul_zero, add_zero] at hr
    have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hr; rwa [Real.sqrt_one] at hs
  have hA := (Complex.continuous_ofReal.continuousAt.tendsto.comp hsqrt).add
    (tendsto_const_nhds (x := Complex.I)); rw [Complex.ofReal_one] at hA
  have hsub := hsqrt.sub (tendsto_inv_atTop_zero (𝕜 := ℝ)); rw [sub_zero] at hsub
  have hB := Complex.continuous_ofReal.continuousAt.tendsto.comp hsub; rw [Complex.ofReal_one] at hB
  have hdR := ((tendsto_const_nhds (x := (1 : ℝ))).add hinv2).mul
    (tendsto_const_nhds (x := Real.sqrt 2)); rw [add_zero, one_mul] at hdR
  have hnum := hA.mul hB; rw [mul_one] at hnum
  exact hnum.div (Complex.continuous_ofReal.continuousAt.tendsto.comp hdR) csqrt2_ne_zero
/-- As `h → -∞`, `pyramidSummitCoupling h` tends to `exp (-i π / 4) = (1 - i) / √2`. -/
theorem tendsto_pyramidSummitCoupling_atBot :
    Tendsto pyramidSummitCoupling atBot (nhds (Complex.exp (-Complex.I * (Real.pi / 4 : ℂ)))) := by
  have hneg_symm (h : ℝ) : pyramidSummitCoupling (-h) = star (pyramidSummitCoupling h) := by
    rw [pyramidSummitCoupling_eq, pyramidSummitCoupling_eq]
    simp only [even_two.neg_pow, RCLike.star_def, map_div₀, map_mul, map_add, Complex.conj_ofReal,
      Complex.conj_I, Complex.ofReal_neg]; ring
  have hconj_lim : star (Complex.exp (Complex.I * (Real.pi / 4 : ℂ))) =
      Complex.exp (-Complex.I * (Real.pi / 4 : ℂ)) := by
    rw [RCLike.star_def, ← Complex.exp_conj]; congr 1; simp [map_div₀, map_ofNat]
  rw [← hconj_lim]; exact ((continuous_star.continuousAt.tendsto.comp
    tendsto_pyramidSummitCoupling_atTop).comp Filter.tendsto_neg_atBot_atTop).congr fun h ↦ by
      simp [hneg_symm]
/-- Asymptotic root check: `pyramidLoopPoly 0 (exp (±i π / 4)) = 0`. -/
theorem pyramidLoopPoly_asymptotic_eq_zero :
    pyramidLoopPoly 0 (Complex.exp (Complex.I * (Real.pi / 4 : ℂ))) = 0 ∧
      pyramidLoopPoly 0 (Complex.exp (-Complex.I * (Real.pi / 4 : ℂ))) = 0 := by
  have hpos : (Complex.exp (Complex.I * (Real.pi / 4 : ℂ))) ^ 4 = -1 := by
    rw [← Complex.exp_nat_mul, show (4 : ℕ) * (Complex.I * (Real.pi / 4 : ℂ)) =
      (Real.pi : ℂ) * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]
  have hneg : (Complex.exp (-Complex.I * (Real.pi / 4 : ℂ))) ^ 4 = -1 := by
    rw [← Complex.exp_nat_mul, show (4 : ℕ) * (-Complex.I * (Real.pi / 4 : ℂ)) =
      -((Real.pi : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  exact ⟨by rw [pyramidLoopPoly_def, hpos]; ring, by rw [pyramidLoopPoly_def, hneg]; ring⟩
/-- At the equilateral height `h = √2`, every lateral edge has length `2`. -/
theorem dist_pyrBase0_pyrSummit_sqrt_two : dist pyrBase0 (pyrSummit (Real.sqrt 2)) = 2 := by
  rw [(dist_pyrLateral_edges (Real.sqrt 2)).1, Real.sq_sqrt (by norm_num)]; norm_num [sqrt_four]
private lemma angle_eq_pi_div_three {A B C : EuclideanSpace ℝ (Fin 3)}
    (hnc : ¬Collinear ℝ ({B, A, C} : Set (EuclideanSpace ℝ (Fin 3))))
    (ht : Real.tan (∠ A B C / 2) = Real.tan (Real.pi / 6)) : ∠ A B C = Real.pi / 3 := by
  linarith [Real.injOn_tan ⟨by linarith [Real.pi_pos, angle_pos_of_not_collinear hnc],
    by linarith [angle_lt_pi_of_not_collinear hnc]⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ht]
/-- At `h = √2`, the summit planar angle equals `π / 3`. -/
theorem angle_pyrSummit_sqrt_two : ∠ pyrBase0 (pyrSummit (Real.sqrt 2)) pyrBase1 = Real.pi / 3 := by
  refine angle_eq_pi_div_three (not_collinear_pyrSummit0 (Real.sqrt 2)) ?_
  rw [tan_half_pyrSummitAngle, Real.sq_sqrt (by norm_num),
    show (2 : ℝ) + 1 = 3 by norm_num, Real.tan_pi_div_six]
/-- At `h = √2`, the base planar angle equals `π / 3`. -/
theorem angle_pyrBase_sqrt_two : ∠ (pyrSummit (Real.sqrt 2)) pyrBase0 pyrBase1 = Real.pi / 3 := by
  rw [EuclideanGeometry.angle_comm]; refine angle_eq_pi_div_three (not_collinear_pyrLateral0 _) ?_
  rw [EuclideanGeometry.angle_comm, tan_half_pyrBaseAngle, Real.sq_sqrt (by norm_num),
    show (2 : ℝ) + 2 = 4 by norm_num, sqrt_four, show (2 : ℝ) - 1 = 1 by norm_num,
    show (2 : ℝ) + 1 = 3 by norm_num, Real.tan_pi_div_six]
/-- At `h = √2`, the dihedral cosines around base and summit edges are `-1 / √3` and `1 / 3`. -/
theorem cos_dihedralAngles_sqrt_two :
    Real.cos (signedDihedralAngle pyrBase0 pyrBase1 (pyrSummit (Real.sqrt 2)) pyrBase3) =
      -1 / Real.sqrt 3 ∧ Real.cos (signedDihedralAngle pyrBase1 (pyrSummit (Real.sqrt 2))
        pyrBase0 pyrBase2) = 1 / 3 := by
  rw [cos_signedDihedralAngle_pyrBaseEdge, cos_signedDihedralAngle_pyrSummitEdge,
    Real.sq_sqrt (by norm_num)]; norm_num
/-- Equilateral pyramid (`h = √2`) evaluation of `(Y^(eq))² = ((√2 - 1) (-1 + i √2)) / 3`. -/
theorem pyramidBaseCoupling_sqrt_two_sq : pyramidBaseCoupling (Real.sqrt 2) ^ 2 =
    (((Real.sqrt 2 - 1 : ℝ) : ℂ) * (-1 + Complex.I * (Real.sqrt 2 : ℂ))) / 3 := by
  rw [pyramidBaseCoupling_sq, Real.sq_sqrt (by norm_num)]; push_cast; ring
/-- Equilateral pyramid (`h = √2`) evaluation of `Ỹ^(eq) = (√2 + i) / 3`. -/
theorem pyramidSummitCoupling_sqrt_two :
    pyramidSummitCoupling (Real.sqrt 2) = ((Real.sqrt 2 : ℂ) + Complex.I) / 3 := by
  rw [pyramidSummitCoupling_eq, Real.sq_sqrt (by norm_num), show (2 : ℝ) + 2 = 4 by norm_num,
    sqrt_four]
  push_cast
  field_simp [csqrt2_ne_zero]
  ring_nf
  simp only [csqrt2_sq]
  ring

/-! ### 4. Kramers–Wannier Self-Duality Repair and Complexified Dual Height -/
/-- Repaired Kramers–Wannier self-duality identity for `pyramidLoopPoly` (with factor `16`). -/
theorem pyramidLoopPoly_kramersWannier {Y Wt : ℂ} (hY : 1 + Y ≠ 0) (hWt : 1 + Wt ≠ 0) :
    pyramidLoopPoly (kramersWannier Y) (kramersWannier Wt) =
      (16 / ((1 + Y) ^ 4 * (1 + Wt) ^ 4)) * pyramidLoopPoly Wt Y := by
  rw [kramersWannier_def, kramersWannier_def, pyramidLoopPoly_def, pyramidLoopPoly_def]
  field_simp [hY, hWt]; ring
/-- Graph-level Kramers–Wannier self-duality identity on `loopPolynomial pyramidGraph`. -/
theorem loopPolynomial_pyramidGraph_kramersWannier {Y Wt : ℂ} (hY : 1 + Y ≠ 0) (hWt : 1 + Wt ≠ 0) :
    loopPolynomial pyramidGraph (pyramidEdgeWeight (kramersWannier Y) (kramersWannier Wt)) =
      (16 / ((1 + Y) ^ 4 * (1 + Wt) ^ 4)) *
        loopPolynomial pyramidGraph (pyramidEdgeWeight Wt Y) := by
  rw [loopPolynomial_pyramidGraph, loopPolynomial_pyramidGraph]
  exact pyramidLoopPoly_kramersWannier hY hWt
/-- Genuine-carrier counterexample at `(Y, Wt) = (0, 0)` (`y = 0` on `pyramidGraph`)
disproving the unscaled Kramers–Wannier formula without the factor `16`. -/
theorem loopPolynomial_pyramidGraph_kramersWannier_unscaled_ne :
    (1 + (0 : ℂ) ≠ 0) ∧
      loopPolynomial pyramidGraph (pyramidEdgeWeight (kramersWannier 0) (kramersWannier 0)) = 16 ∧
      (1 / ((1 + (0 : ℂ)) ^ 4 * (1 + (0 : ℂ)) ^ 4)) *
          loopPolynomial pyramidGraph (pyramidEdgeWeight 0 0) = 1 ∧
      loopPolynomial pyramidGraph (pyramidEdgeWeight (kramersWannier 0) (kramersWannier 0)) ≠
        (1 / ((1 + (0 : ℂ)) ^ 4 * (1 + (0 : ℂ)) ^ 4)) *
          loopPolynomial pyramidGraph (pyramidEdgeWeight 0 0) := by
  rw [loopPolynomial_pyramidGraph, loopPolynomial_pyramidGraph, kramersWannier_zero,
    pyramidLoopPoly_def, pyramidLoopPoly_def]; norm_num
/-- Algebraic `(0, 0)` counterexample to the unscaled self-duality equation. -/
theorem pyramidLoopPoly_kramersWannier_unscaled_ne :
    pyramidLoopPoly (kramersWannier 0) (kramersWannier 0) ≠
      (1 / ((1 + (0 : ℂ)) ^ 4 * (1 + (0 : ℂ)) ^ 4)) * pyramidLoopPoly 0 0 := by
  norm_num [kramersWannier_zero, pyramidLoopPoly_def]
/-- Root-duality equivalence away from `-1`. -/
theorem pyramidLoopPoly_kramersWannier_eq_zero_iff {Y Wt : ℂ} (hY : 1 + Y ≠ 0) (hWt : 1 + Wt ≠ 0) :
    pyramidLoopPoly (kramersWannier Wt) (kramersWannier Y) = 0 ↔ pyramidLoopPoly Y Wt = 0 := by
  rw [pyramidLoopPoly_kramersWannier hWt hY]; exact mul_eq_zero_iff_left
    (div_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 4 hWt) (pow_ne_zero 4 hY)))
private lemma re_pyramidBaseCoupling_sq (h : ℝ) :
    (pyramidBaseCoupling h ^ 2).re = -(Real.sqrt 2 - 1) / (h ^ 2 + 1) := by
  rw [pyramidBaseCoupling_sq, Complex.div_ofReal_re]; simp
/-- For every real height `h`, `pyramidBaseCoupling h` avoids the pole `-1`. -/
theorem one_add_pyramidBaseCoupling_ne_zero (h : ℝ) : 1 + pyramidBaseCoupling h ≠ 0 := by
  intro hpole; have hY : pyramidBaseCoupling h = -1 := by linear_combination hpole
  have hsq : (pyramidBaseCoupling h ^ 2).re = 1 := by rw [hY]; norm_num
  linarith [re_pyramidBaseCoupling_sq h, div_neg_of_neg_of_pos
    (by linarith [sqrt2_gt_one] : -(Real.sqrt 2 - 1) < 0) (by positivity : 0 < h ^ 2 + 1)]
/-- For every real height `h`, `pyramidSummitCoupling h` avoids the pole `-1`. -/
theorem one_add_pyramidSummitCoupling_ne_zero (h : ℝ) : 1 + pyramidSummitCoupling h ≠ 0 := by
  intro hpole; have hYt : pyramidSummitCoupling h = -1 := by linear_combination hpole
  have hre_neg : (pyramidSummitCoupling h).re = -1 := by rw [hYt]; simp
  have hre : (pyramidSummitCoupling h).re =
      Real.sqrt (h ^ 2 + 2) * (Real.sqrt (h ^ 2 + 2) - 1) / ((h ^ 2 + 1) * Real.sqrt 2) := by
    rw [pyramidSummitCoupling_eq, Complex.div_ofReal_re]; simp
  have hu_gt1 : 1 < Real.sqrt (h ^ 2 + 2) := Real.lt_sqrt_of_sq_lt (by linarith [sq_nonneg h])
  linarith [show 0 < (pyramidSummitCoupling h).re by
    rw [hre]; exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)]

/-- For every real height `h`, `pyramidBaseCoupling h` avoids `+1`. -/
theorem pyramidBaseCoupling_ne_one (h : ℝ) : pyramidBaseCoupling h ≠ 1 := by
  intro hY1
  have hsq : (pyramidBaseCoupling h ^ 2).re = 1 := by
    rw [hY1]
    norm_num
  have hneg : -(Real.sqrt 2 - 1) / (h ^ 2 + 1) < 0 :=
    div_neg_of_neg_of_pos (by linarith [sqrt2_gt_one]) (by positivity)
  linarith [re_pyramidBaseCoupling_sq h]

/-- For every real height `h`, `pyramidSummitCoupling h` avoids `+1`. -/
theorem pyramidSummitCoupling_ne_one (h : ℝ) : pyramidSummitCoupling h ≠ 1 := by
  by_cases hh0 : h = 0
  · subst hh0
    rw [pyramidSummitCoupling_zero]
    intro h1
    have hre := congrArg Complex.re h1
    simp only [Complex.ofReal_re, Complex.one_re] at hre
    have hlt : Real.sqrt 2 < 2 := by
      rw [← sqrt_four]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  · intro h1
    have him1 : (pyramidSummitCoupling h).im = 0 := by
      rw [h1]
      simp
    have him : (pyramidSummitCoupling h).im =
        h * (Real.sqrt (h ^ 2 + 2) - 1) / ((h ^ 2 + 1) * Real.sqrt 2) := by
      rw [pyramidSummitCoupling_eq, Complex.div_ofReal_im]
      simp [mul_comm]
    have hu_gt1 : 1 < Real.sqrt (h ^ 2 + 2) := Real.lt_sqrt_of_sq_lt (by linarith [sq_nonneg h])
    have hne : h * (Real.sqrt (h ^ 2 + 2) - 1) / ((h ^ 2 + 1) * Real.sqrt 2) ≠ 0 :=
      div_ne_zero (mul_ne_zero hh0 (by linarith)) (by positivity)
    exact hne (him.symm.trans him1)

/-- Unconditional non-vacuity witness for `isingPartition_pyramidGraph_eq_zero_of_geometric`:
for every real height `h : ℝ`, there exist non-singular complex Ising couplings realizing the 3D
pyramid geometric weights and annihilating `isingPartition pyramidGraph`. -/
theorem exists_isingPartition_pyramidGraph_geometric_eq_zero (h : ℝ) :
    ∃ y : E(pyramidGraph) → ℂ,
      (∀ e : E(pyramidGraph), Complex.cosh (y e) ≠ 0) ∧
      (∀ e : E(pyramidGraph),
        Complex.tanh (y e) =
          pyramidEdgeWeight (pyramidBaseCoupling h) (pyramidSummitCoupling h) e) ∧
      isingPartition pyramidGraph y = 0 := by
  obtain ⟨yB, hyB_cosh, hyB_tanh⟩ :=
    exists_cosh_ne_zero_and_tanh_eq (pyramidBaseCoupling_ne_one h)
      (fun hm1 ↦ one_add_pyramidBaseCoupling_ne_zero h (by rw [hm1]; ring))
  obtain ⟨yS, hyS_cosh, hyS_tanh⟩ :=
    exists_cosh_ne_zero_and_tanh_eq (pyramidSummitCoupling_ne_one h)
      (fun hm1 ↦ one_add_pyramidSummitCoupling_ne_zero h (by rw [hm1]; ring))
  let y : E(pyramidGraph) → ℂ := fun e ↦ if e.1.1 < 4 then yB else yS
  have hc : ∀ e : E(pyramidGraph), Complex.cosh (y e) ≠ 0 := fun e ↦ by
    dsimp only [y]
    split_ifs
    · exact hyB_cosh
    · exact hyS_cosh
  have ht : ∀ e : E(pyramidGraph),
      Complex.tanh (y e) =
        pyramidEdgeWeight (pyramidBaseCoupling h) (pyramidSummitCoupling h) e := fun e ↦ by
    dsimp only [y, pyramidEdgeWeight]
    split_ifs
    · exact hyB_tanh
    · exact hyS_tanh
  exact ⟨y, hc, ht, isingPartition_pyramidGraph_eq_zero_of_geometric h y hc ht⟩
/-- Both `(Y^(eq), Ỹ^(eq))` and `(𝒟[Ỹ^(eq)], 𝒟[Y^(eq)])` are roots of `pyramidLoopPoly`. -/
theorem pyramidLoopPoly_kramersWannier_equilateral_eq_zero :
    pyramidLoopPoly (pyramidBaseCoupling (Real.sqrt 2))
        (pyramidSummitCoupling (Real.sqrt 2)) = 0 ∧
      pyramidLoopPoly (kramersWannier (pyramidSummitCoupling (Real.sqrt 2)))
        (kramersWannier (pyramidBaseCoupling (Real.sqrt 2))) = 0 :=
  ⟨pyramidLoopPoly_geometric_eq_zero _, (pyramidLoopPoly_kramersWannier_eq_zero_iff
    (one_add_pyramidBaseCoupling_ne_zero _) (one_add_pyramidSummitCoupling_ne_zero _)).mpr
      (pyramidLoopPoly_geometric_eq_zero _)⟩
/-- Kramers–Wannier dual of the equilateral summit coupling: `𝒟[Ỹ^(eq)] = (1 - i) / (2 + √2)`. -/
theorem kramersWannier_pyramidSummitCoupling_sqrt_two :
    kramersWannier (pyramidSummitCoupling (Real.sqrt 2)) =
      (1 - Complex.I) / (2 + (Real.sqrt 2 : ℂ)) := by
  have h1 : 1 + ((Real.sqrt 2 : ℂ) + Complex.I) / 3 ≠ 0 :=
    pyramidSummitCoupling_sqrt_two ▸ one_add_pyramidSummitCoupling_ne_zero (Real.sqrt 2)
  rw [pyramidSummitCoupling_sqrt_two, kramersWannier_def, div_eq_div_iff h1 two_add_csqrt2_ne]
  ring_nf; simp only [csqrt2_sq, Complex.I_sq]; ring
/-- Square of the dual equilateral summit coupling: `(𝒟[Ỹ^(eq)])² = i (2 √2 - 3)`. -/
theorem kramersWannier_pyramidSummitCoupling_sqrt_two_sq :
    kramersWannier (pyramidSummitCoupling (Real.sqrt 2)) ^ 2 =
      Complex.I * (2 * (Real.sqrt 2 : ℂ) - 3) := by
  rw [kramersWannier_pyramidSummitCoupling_sqrt_two, div_pow,
    div_eq_iff (pow_ne_zero 2 two_add_csqrt2_ne)]
  ring_nf; simp only [csqrt2_pow3, csqrt2_sq, Complex.I_sq]; ring
/-- Real-height impossibility: no real `h : ℝ` gives `pyramidBaseCoupling h ^ 2 = (𝒟[Ỹ^(eq)])²`. -/
theorem pyramidBaseCoupling_sq_ne_kramersWannier_equilateral_sq (h : ℝ) :
    pyramidBaseCoupling h ^ 2 ≠ kramersWannier (pyramidSummitCoupling (Real.sqrt 2)) ^ 2 := by
  intro heq; have hre0 : (kramersWannier (pyramidSummitCoupling (Real.sqrt 2)) ^ 2).re = 0 := by
    rw [kramersWannier_pyramidSummitCoupling_sqrt_two_sq,
      show (2 * (Real.sqrt 2 : ℂ) - 3) = (((2 * Real.sqrt 2 - 3 : ℝ)) : ℂ) by push_cast; ring]; simp
  have h0 : -(Real.sqrt 2 - 1) / (h ^ 2 + 1) = 0 := by rw [← re_pyramidBaseCoupling_sq h, heq, hre0]
  linarith [div_neg_of_neg_of_pos (by linarith [sqrt2_gt_one] : -(Real.sqrt 2 - 1) < 0)
    (by positivity : 0 < h ^ 2 + 1)]
/-- Holomorphically complexified base-edge squared coupling formula for `h : ℂ`. -/
noncomputable def complexPyramidBaseCouplingSq (h : ℂ) : ℂ :=
  ((-1 + Complex.I * h) * ((Real.sqrt 2 - 1 : ℝ) : ℂ)) / (h ^ 2 + 1)
/-- Definitional unfolding of `complexPyramidBaseCouplingSq`. -/
theorem complexPyramidBaseCouplingSq_def (h : ℂ) : complexPyramidBaseCouplingSq h =
    ((-1 + Complex.I * h) * ((Real.sqrt 2 - 1 : ℝ) : ℂ)) / (h ^ 2 + 1) := by rfl
/-- Agreement of `complexPyramidBaseCouplingSq` with `pyramidBaseCoupling h ^ 2` on `h : ℝ`. -/
@[simp, grind =] theorem complexPyramidBaseCouplingSq_ofReal (h : ℝ) :
    complexPyramidBaseCouplingSq (h : ℂ) = pyramidBaseCoupling h ^ 2 := by
  rw [pyramidBaseCoupling_sq, complexPyramidBaseCouplingSq_def]; push_cast; rfl
/-- Complexified dual height `h^(eq)_dual = -(1 + √2) + i` for the equilateral pyramid. -/
noncomputable def equilateralDualComplexHeight : ℂ := -(1 + (Real.sqrt 2 : ℂ)) + Complex.I
/-- Definitional unfolding of `equilateralDualComplexHeight`. -/
theorem equilateralDualComplexHeight_def :
    equilateralDualComplexHeight = -(1 + (Real.sqrt 2 : ℂ)) + Complex.I := by rfl
/-- Non-vanishing of `equilateralDualComplexHeight ^ 2 + 1`. -/
theorem equilateralDualComplexHeight_sq_add_one_ne_zero :
    equilateralDualComplexHeight ^ 2 + 1 ≠ 0 := by
  intro h0; have him : (equilateralDualComplexHeight ^ 2 + 1).im = -2 * (1 + Real.sqrt 2) := by
    rw [equilateralDualComplexHeight_def]; simp [sq]; ring
  rw [h0, Complex.zero_im] at him; linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
/-- At `h = equilateralDualComplexHeight`, `complexPyramidBaseCouplingSq h = (𝒟[Ỹ^(eq)])²`. -/
theorem complexPyramidBaseCouplingSq_equilateralDualComplexHeight :
    complexPyramidBaseCouplingSq equilateralDualComplexHeight =
      kramersWannier (pyramidSummitCoupling (Real.sqrt 2)) ^ 2 := by
  rw [complexPyramidBaseCouplingSq_def, kramersWannier_pyramidSummitCoupling_sqrt_two_sq,
    div_eq_iff equilateralDualComplexHeight_sq_add_one_ne_zero, equilateralDualComplexHeight_def]
  push_cast; ring_nf; simp only [csqrt2_pow3, csqrt2_sq, I_pow3, Complex.I_sq]; ring
/-- At `h = equilateralDualComplexHeight`, there exists `w : ℂ` with `w² = h² + 2` (explicitly
`w = (1 + i) / pyramidBaseCoupling √2`) fitting the complexified summit formula for `𝒟[Y^(eq)]`. -/
theorem exists_sqrt_complexPyramidSummitCoupling_eq_kramersWannier :
    ∃ w : ℂ, w ^ 2 = equilateralDualComplexHeight ^ 2 + 2 ∧
      ((w + Complex.I * equilateralDualComplexHeight) * (w - 1)) /
          ((equilateralDualComplexHeight ^ 2 + 1) * (Real.sqrt 2 : ℂ)) =
        kramersWannier (pyramidBaseCoupling (Real.sqrt 2)) := by
  have hY2_raw := pyramidBaseCoupling_sqrt_two_sq
  have h1Y_raw := one_add_pyramidBaseCoupling_ne_zero (Real.sqrt 2)
  have hY_ne_raw : pyramidBaseCoupling (Real.sqrt 2) ≠ 0 := by
    intro h0; have hre := re_pyramidBaseCoupling_sq (Real.sqrt 2)
    rw [h0, Real.sq_sqrt (by norm_num)] at hre; simp at hre; linarith [sqrt2_gt_one]
  generalize hY_def : pyramidBaseCoupling (Real.sqrt 2) = Y at hY2_raw h1Y_raw hY_ne_raw ⊢
  refine ⟨(1 + Complex.I) / Y, ?_, ?_⟩
  · rw [div_pow, equilateralDualComplexHeight_def]; field_simp [hY_ne_raw]
    rw [hY2_raw]; push_cast; field_simp; ring_nf
    simp only [csqrt2_pow4, csqrt2_pow3, csqrt2_sq, I_pow3, Complex.I_sq]; ring
  · rw [kramersWannier_def]; field_simp [hY_ne_raw, h1Y_raw,
      equilateralDualComplexHeight_sq_add_one_ne_zero, csqrt2_ne_zero]
    rw [equilateralDualComplexHeight_def]; apply mul_left_cancel₀ (three_ne_zero' ℂ)
    have hY2 : Y ^ 2 = ((Real.sqrt 2 : ℂ) - 1) * (-1 + Complex.I * (Real.sqrt 2 : ℂ)) / 3 := by
      rw [hY2_raw]; push_cast; rfl
    have hY3 : Y ^ 3 = Y * (((Real.sqrt 2 : ℂ) - 1) * (-1 + Complex.I * (Real.sqrt 2 : ℂ)) / 3) :=
      (pow_succ' Y 2).trans (congrArg (Y * ·) hY2)
    ring_nf; simp only [hY3, hY2]; ring_nf
    simp only [csqrt2_pow5, csqrt2_pow4, csqrt2_pow3, csqrt2_sq, I_pow4, I_pow3, Complex.I_sq]; ring
end Papers.arxiv_2409_11109
