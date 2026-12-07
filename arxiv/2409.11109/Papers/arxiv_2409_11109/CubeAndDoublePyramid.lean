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

public import PaperLib.Combinatorics.ElectricalNetwork.Platonic
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Combinatorics.Graph.Simple
public import Papers.arxiv_2409_11109.CirclePattern
public import Papers.arxiv_2409_11109.KramersWannier
public import Papers.arxiv_2409_11109.LoopPolynomial
public import TauCeti.Combinatorics.Graph.Isomorphism

import Mathlib.Geometry.Euclidean.Triangle

/-!
# Cube and Double-Pyramid Ising Loop Polynomials, Polyhedral Zeros, and Kramers–Wannier Duality

This module formalizes Section I.D (*Examples: Cube and Double-Pyramid*) and the 5-parameter cubic
loop polynomial of Section II (*The flexible double pyramid*, Figure 11) of Iñaki Garay and
Etera R. Livine, *Geometric Formula for 2d Ising Zeros: Examples & Numerics* (`arXiv:2409.11109v4`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2409_11109.cubeGraph`, `Papers.arxiv_2409_11109.cubeGraphIsoHypercube`,
  `Papers.arxiv_2409_11109.cubeEdgeWeight`, `Papers.arxiv_2409_11109.cubeLoopPoly5`,
  `Papers.arxiv_2409_11109.loopPolynomial_cubeGraph_five`,
  `Papers.arxiv_2409_11109.cubeHomoLoopPoly`, `Papers.arxiv_2409_11109.doublePyramidGraph`,
  `Papers.arxiv_2409_11109.doublePyramidGraphIsoOctahedron`,
  `Papers.arxiv_2409_11109.doublePyramidHomoLoopPoly`,
  `Papers.arxiv_2409_11109.loopPolynomial_doublePyramidGraph_const`.
- `Papers.arxiv_2409_11109.regularCubeCoupling`,
  `Papers.arxiv_2409_11109.regularCubeCompanionRoot`,
  `Papers.arxiv_2409_11109.edgeGeometricCoupling_regularCube`,
  `Papers.arxiv_2409_11109.doublePyramidHomoLoopPoly_eq_zero_iff`,
  `Papers.arxiv_2409_11109.regularOctahedronCoupling`,
  `Papers.arxiv_2409_11109.edgeGeometricCoupling_regularOctahedron_base`,
  `Papers.arxiv_2409_11109.edgeGeometricCoupling_regularOctahedron_side`,
  `Papers.arxiv_2409_11109.cubeHomoLoopPoly_eq_zero_iff`,
  `Papers.arxiv_2409_11109.cubeHomoLoopPoly_kramersWannier`,
  `Papers.arxiv_2409_11109.doublePyramidHomoLoopPoly_kramersWannier`.

## Source correspondence

- Section I.D (`\label{fig:cube}`, lines 1260–1426) and Section II (`\label{fig:doubleP}`, lines
  1519–1575) of `arXiv:2409.11109v4` (`IsingCheck-arxiv-vf.tex`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_11109

open Finset Function Set Graph
open scoped EuclideanGeometry InnerProductSpace Matrix

private def finLinkGraph {n m : ℕ} (s t : Fin m → Fin n) : Graph (Fin n) (Fin m) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := s(x, y) = s(s e, t e)
  isLink_symm _ _ := { symm _ _ h := by rwa [Sym2.eq_swap] }
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 :=
    (Sym2.eq_iff.mp (h1.trans h2.symm)).elim (.inl ∘ And.left) (.inr ∘ And.left)
  edge_mem_iff_exists_isLink e := ⟨fun _ ↦ ⟨s e, t e, rfl⟩, fun _ ↦ trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial

private lemma finLinkGraph_incidenceCount {n m : ℕ} (s t : Fin m → Fin n) (x : Fin n) :
    (finLinkGraph s t).incidenceCount x =
      (Finset.univ.filter fun e : Fin m ↦ x ∈ s(s e, t e)).card := by
  have hinc (e : Fin m) : (finLinkGraph s t).Inc e x ↔ x ∈ s(s e, t e) :=
    ⟨fun ⟨y, h⟩ ↦ h ▸ Sym2.mem_mk_left x y,
      fun hx ↦ let ⟨y, hy⟩ := Sym2.mem_iff_exists.mp hx; ⟨y, hy.symm⟩⟩
  rw [incidenceCount_def, ← Set.ncard_coe_finset]
  exact congrArg Set.ncard (Set.ext fun _ ↦ by simp [hinc])

/-! ### 1. Cubic Graph `cubeGraph`, Hypercube Isomorphism, and 5-Parameter Loop Polynomial -/

/-- Source vertex of each link of `cubeGraph`, where `Fin 8` indexes the 8 faces of Figure 11
(`0 = BCE`, `1 = ABE`, `2 = ADE`, `3 = CDE` on `E`; `4 = BCF`, `5 = ABF`, `6 = ADF`, `7 = CDF`
on `F`) and `Fin 12` indexes the 12 shared edges (`0 = BC`, `1 = AD`, `2 = AB`, `3 = CD`,
`4 = BE`, `5 = CE`, `6 = BF`, `7 = CF`, `8 = AE`, `9 = DE`, `10 = AF`, `11 = DF`). -/
def cubeSrc : Fin 12 → Fin 8
  | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3 | 4 => 0 | 5 => 3
  | 6 => 4 | 7 => 7 | 8 => 1 | 9 => 2 | 10 => 5 | 11 => 6
/-- Target vertex of each of the 12 links of `cubeGraph` matching Figure 11. -/
def cubeTgt : Fin 12 → Fin 8
  | 0 => 4 | 1 => 6 | 2 => 5 | 3 => 7 | 4 => 1 | 5 => 0
  | 6 => 5 | 7 => 4 | 8 => 2 | 9 => 3 | 10 => 6 | 11 => 7
/-- Unordered endpoint pair in `Sym2 (Fin 8)` of each link `e : Fin 12` of `cubeGraph`. -/
def cubeEnds (e : Fin 12) : Sym2 (Fin 8) := s(cubeSrc e, cubeTgt e)
theorem cubeEnds_def (e : Fin 12) : cubeEnds e = s(cubeSrc e, cubeTgt e) := by rfl

/-- Cubic multigraph on `Fin 8` and `Fin 12` dual to the double pyramid in Figure 11. -/
def cubeGraph : Graph (Fin 8) (Fin 12) := finLinkGraph cubeSrc cubeTgt

@[simp, grind =] theorem vertexSet_cubeGraph : V(cubeGraph) = Set.univ := by rfl
@[simp, grind =] theorem edgeSet_cubeGraph : E(cubeGraph) = Set.univ := by rfl
@[simp, grind =] theorem cubeGraph_isLink_iff (e : Fin 12) (x y : Fin 8) :
    cubeGraph.IsLink e x y ↔ s(x, y) = cubeEnds e := by rfl
theorem cubeGraph_isLink_src_tgt (e : Fin 12) : cubeGraph.IsLink e (cubeSrc e) (cubeTgt e) := by rfl
/-- Finite vertex-set instance on `V(cubeGraph)`. -/
instance instFintypeVertexSetCubeGraph : Fintype V(cubeGraph) :=
  inferInstanceAs (Fintype (Set.univ : Set (Fin 8)))
/-- Finite edge-set instance on `E(cubeGraph)`. -/
instance instFintypeEdgeSetCubeGraph : Fintype E(cubeGraph) :=
  inferInstanceAs (Fintype (Set.univ : Set (Fin 12)))
/-- `cubeGraph` has no self-loops. -/
instance instLooplessCubeGraph : cubeGraph.Loopless where
  not_isLoopAt := by change ∀ (e : Fin 12) (x : Fin 8), s(x, x) ≠ cubeEnds e; decide
private lemma cubeEnds_injective : Function.Injective cubeEnds := by decide
/-- `cubeGraph` has no parallel edges. -/
instance instSimpleCubeGraph : cubeGraph.Simple where
  eq_of_isLink _ _ _ _ he hf := cubeEnds_injective (Eq.trans (Eq.symm he) hf)
/-- The cubic graph `cubeGraph` is $3$-regular (trivalent). -/
theorem cubeGraph_isRegularOfDegree : cubeGraph.IsRegularOfDegree 3 := by
  rw [cubeGraph.isRegularOfDegree_iff_incidenceCount_eq (fun x _ ↦ cubeGraph.finite_incidenceSet x)]
  rintro x -; rw [show cubeGraph = finLinkGraph cubeSrc cubeTgt from rfl,
    finLinkGraph_incidenceCount]; fin_cases x <;> decide

/-- Binary coordinate encoding of the 8 double-pyramid face nodes in `Fin 3 → Bool`. -/
def cubeVertexToBits : Fin 8 → (Fin 3 → Bool)
  | 0 => ![false, false, false] | 1 => ![false, true, false]
  | 2 => ![false, true, true]   | 3 => ![false, false, true]
  | 4 => ![true, false, false]  | 5 => ![true, true, false]
  | 6 => ![true, true, true]    | 7 => ![true, false, true]
/-- Inverse of `cubeVertexToBits`, recovering the face node in `Fin 8` from its 3 bits. -/
def cubeBitsToVertex (b : Fin 3 → Bool) : Fin 8 :=
  match b 0, b 1, b 2 with
  | false, false, false => 0 | false, true, false => 1
  | false, true, true => 2   | false, false, true => 3
  | true, false, false => 4  | true, true, false => 5
  | true, true, true => 6    | true, false, true => 7
/-- Equivalence `Fin 8 ≃ (Fin 3 → Bool)` identifying `cubeGraph` vertices with $3$-bit strings. -/
def cubeVertexEquiv : Fin 8 ≃ (Fin 3 → Bool) where
  toFun := cubeVertexToBits
  invFun := cubeBitsToVertex
  left_inv x := by fin_cases x <;> rfl
  right_inv := by decide

private lemma cubeEdge_adj_hypercube (e : Fin 12) :
    (SimpleGraph.hypercubeGraph 3).Adj
      (cubeVertexToBits (cubeSrc e)) (cubeVertexToBits (cubeTgt e)) := by
  rw [SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one]; revert e; decide
private lemma exists_cubeEdge_of_hammingDist_eq_one {u w : Fin 8}
    (h : hammingDist (cubeVertexToBits u) (cubeVertexToBits w) = 1) :
    ∃ e : Fin 12, s(u, w) = cubeEnds e := by revert u w h; decide

/-- Explicit multigraph isomorphism between `cubeGraph` and the canonical $3$-dimensional hypercube
`Graph.ofSimpleGraph (SimpleGraph.hypercubeGraph 3)`. -/
noncomputable def cubeGraphIsoHypercube :
    cubeGraph.Iso (Graph.ofSimpleGraph (SimpleGraph.hypercubeGraph 3)) := by
  have hcb (v : Fin 3 → Bool) : cubeVertexToBits (cubeBitsToVertex v) = v :=
    cubeVertexEquiv.right_inv v
  have hinj : Function.Injective cubeVertexToBits := cubeVertexEquiv.injective
  let f : E(cubeGraph) → E(Graph.ofSimpleGraph (SimpleGraph.hypercubeGraph 3)) := fun e ↦
    ⟨Sym2.map cubeVertexToBits (cubeEnds e.1), cubeEdge_adj_hypercube e.1⟩
  have hf_inj : Function.Injective f := fun _ _ h ↦
    Subtype.ext <| cubeEnds_injective (Sym2.map.injective hinj (congrArg Subtype.val h))
  have hf_surj : Function.Surjective f := by
    rintro ⟨z, hz⟩; refine Sym2.ind (fun x y hxy ↦ ?_) z hz
    have hadj := SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one.mp hxy
    rw [← hcb x, ← hcb y] at hadj
    obtain ⟨e, he⟩ := exists_cubeEdge_of_hammingDist_eq_one hadj
    refine ⟨⟨e, trivial⟩, Subtype.ext ?_⟩
    change Sym2.map cubeVertexToBits (cubeEnds e) = s(x, y)
    rw [← he]; exact congrArg₂ (fun a b ↦ s(a, b)) (hcb x) (hcb y)
  refine { vertexEquiv := (Equiv.Set.univ (Fin 8)).trans
             (cubeVertexEquiv.trans (Equiv.Set.univ (Fin 3 → Bool)).symm)
           edgeEquiv := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
           map_isLink_iff := fun e x y ↦ ?_ }
  change (Sym2.map cubeVertexToBits (cubeEnds e.1) = Sym2.map cubeVertexToBits s(x.1, y.1) ∧
      Sym2.map cubeVertexToBits (cubeEnds e.1) ∈ (SimpleGraph.hypercubeGraph 3).edgeSet) ↔
    s(x.1, y.1) = cubeEnds e.1
  rw [(Sym2.map.injective hinj).eq_iff, eq_comm]; exact ⟨And.left, fun h ↦ ⟨h, (f e).2⟩⟩

/-- Five-parameter symmetric edge-weight assignment `(Yu, Yd, Ys, Ysu, Ysd)` on `cubeGraph`. -/
def cubeEdgeWeight (Yu Yd Ys Ysu Ysd : ℂ) : Fin 12 → ℂ
  | 0 => Yu | 1 => Yd | 2 | 3 => Ys | 4 | 5 | 6 | 7 => Ysu | 8 | 9 | 10 | 11 => Ysd
theorem cubeEdgeWeight_def (Yu Yd Ys Ysu Ysd : ℂ) (e : Fin 12) :
    cubeEdgeWeight Yu Yd Ys Ysu Ysd e =
      match e with
      | 0 => Yu | 1 => Yd | 2 | 3 => Ys | 4 | 5 | 6 | 7 => Ysu | 8 | 9 | 10 | 11 => Ysd := by rfl
@[simp, grind =] lemma cubeEdgeWeight_zero (a b c d f) : cubeEdgeWeight a b c d f 0 = a := by rfl
@[simp, grind =] lemma cubeEdgeWeight_one (a b c d f) : cubeEdgeWeight a b c d f 1 = b := by rfl
@[simp, grind =] lemma cubeEdgeWeight_two (a b c d f) : cubeEdgeWeight a b c d f 2 = c := by rfl
@[simp, grind =] lemma cubeEdgeWeight_three (a b c d f) : cubeEdgeWeight a b c d f 3 = c := by rfl
@[simp, grind =] lemma cubeEdgeWeight_four (a b c d f) : cubeEdgeWeight a b c d f 4 = d := by rfl
@[simp, grind =] lemma cubeEdgeWeight_five (a b c d f) : cubeEdgeWeight a b c d f 5 = d := by rfl
@[simp, grind =] lemma cubeEdgeWeight_six (a b c d f) : cubeEdgeWeight a b c d f 6 = d := by rfl
@[simp, grind =] lemma cubeEdgeWeight_seven (a b c d f) : cubeEdgeWeight a b c d f 7 = d := by rfl
@[simp, grind =] lemma cubeEdgeWeight_eight (a b c d f) : cubeEdgeWeight a b c d f 8 = f := by rfl
@[simp, grind =] lemma cubeEdgeWeight_nine (a b c d f) : cubeEdgeWeight a b c d f 9 = f := by rfl
@[simp, grind =] lemma cubeEdgeWeight_ten (a b c d f) : cubeEdgeWeight a b c d f 10 = f := by rfl
@[simp, grind =] lemma cubeEdgeWeight_eleven (a b c d f) : cubeEdgeWeight a b c d f 11 = f := by rfl
theorem cubeEdgeWeight_const (Y : ℂ) :
    cubeEdgeWeight Y Y Y Y Y = fun _ ↦ Y := by ext e; fin_cases e <;> rfl

/-- Five-parameter factored loop polynomial $P_{\mathrm{cube}}[Y_u, Y_d, Y_s, Y_{su}, Y_{sd}]$
(Section II, lines 1558–1574). -/
def cubeLoopPoly5 (Yu Yd Ys Ysu Ysd : ℂ) : ℂ :=
  Ys ^ 2 * (Ysd ^ 2 + Ysu ^ 2) ^ 2 + (1 + Ysd ^ 2 * Ysu ^ 2) ^ 2 +
    2 * Ys * Yu * Ysu ^ 2 * (1 + Ysd ^ 2) ^ 2 + 2 * Ys * Yd * Ysd ^ 2 * (1 + Ysu ^ 2) ^ 2 +
    4 * Yu * Yd * Ysu ^ 2 * Ysd ^ 2 + 4 * Yu * Yd * Ys ^ 2 * Ysu ^ 2 * Ysd ^ 2
theorem cubeLoopPoly5_def (Yu Yd Ys Ysu Ysd : ℂ) :
    cubeLoopPoly5 Yu Yd Ys Ysu Ysd =
      Ys ^ 2 * (Ysd ^ 2 + Ysu ^ 2) ^ 2 + (1 + Ysd ^ 2 * Ysu ^ 2) ^ 2 +
        2 * Ys * Yu * Ysu ^ 2 * (1 + Ysd ^ 2) ^ 2 + 2 * Ys * Yd * Ysd ^ 2 * (1 + Ysu ^ 2) ^ 2 +
        4 * Yu * Yd * Ysu ^ 2 * Ysd ^ 2 + 4 * Yu * Yd * Ys ^ 2 * Ysu ^ 2 * Ysd ^ 2 := by rfl

private lemma prod_fin12 (g : Fin 12 → ℂ) : (∏ e : Fin 12, g e) =
    g 0 * g 1 * g 2 * g 3 * g 4 * g 5 * g 6 * g 7 * g 8 * g 9 * g 10 * g 11 := by
  have hu : (Finset.univ : Finset (Fin 12)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} := by decide
  rw [hu]; repeat rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]; ring
private def fin8Tuple (p : ((Bool × Bool) × (Bool × Bool)) × ((Bool × Bool) × (Bool × Bool))) :
    Fin 8 → Bool
  | 0 => p.1.1.1 | 1 => p.2.1.1 | 2 => p.1.1.2 | 3 => p.2.1.2
  | 4 => p.2.2.1 | 5 => p.1.2.1 | 6 => p.2.2.2 | 7 => p.1.2.2
private def fin8BipartiteEquiv :
    ((Bool × Bool) × (Bool × Bool)) × ((Bool × Bool) × (Bool × Bool)) ≃ (Fin 8 → Bool) where
  toFun := fin8Tuple
  invFun σ := (((σ 0, σ 2), (σ 5, σ 7)), ((σ 1, σ 3), (σ 4, σ 6)))
  left_inv _ := rfl
  right_inv σ := by ext i; fin_cases i <;> rfl
private lemma sum_fin8_bool {inst : Fintype (Fin 8 → Bool)} (G : (Fin 8 → Bool) → ℂ) :
    (@Finset.univ (Fin 8 → Bool) inst).sum G = ∑ pq, G (fin8Tuple pq) := by
  rw [Subsingleton.elim inst inferInstance]; exact (fin8BipartiteEquiv.sum_comp G).symm
private lemma sum_prod_four_bool (f₁ f₂ f₃ f₄ : Bool → ℂ) :
    (∑ q : (Bool × Bool) × (Bool × Bool), f₁ q.1.1 * f₂ q.1.2 * f₃ q.2.1 * f₄ q.2.2) =
      (∑ b, f₁ b) * (∑ b, f₂ b) * (∑ b, f₃ b) * (∑ b, f₄ b) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]; ring
private lemma sum_bool_three_isingSpin (A B C : ℂ) :
    (∑ b : Bool, (1 + A * (ProbabilityTheory.isingSpin b : ℂ)) *
        (1 + B * (ProbabilityTheory.isingSpin b : ℂ)) *
        (1 + C * (ProbabilityTheory.isingSpin b : ℂ))) = 2 * (1 + A * B + B * C + C * A) := by
  rw [Fintype.sum_bool, ProbabilityTheory.isingSpin_true, ProbabilityTheory.isingSpin_false]
  push_cast; ring
/-- Exact evaluation of `loopPolynomial` on `cubeGraph` for `cubeEdgeWeight Yu Yd Ys Ysu Ysd`. -/
theorem loopPolynomial_cubeGraph_five (Yu Yd Ys Ysu Ysd : ℂ) :
    loopPolynomial cubeGraph (fun e ↦ cubeEdgeWeight Yu Yd Ys Ysu Ysd e.1) =
      cubeLoopPoly5 Yu Yd Ys Ysu Ysd := by
  rw [loopPolynomial_eq_inv_two_pow_sum_univ cubeGraph vertexSet_cubeGraph edgeSet_cubeGraph
    cubeSrc cubeTgt cubeGraph_isLink_src_tgt, Fintype.card_fin,
    inv_mul_eq_iff_eq_mul₀ (by norm_num : (2 : ℂ) ^ 8 ≠ 0),
    sum_fin8_bool (fun σ ↦ ∏ e : Fin 12, (1 + cubeEdgeWeight Yu Yd Ys Ysu Ysd e *
      ((ProbabilityTheory.isingSpin (σ (cubeSrc e)) : ℂ) *
        (ProbabilityTheory.isingSpin (σ (cubeTgt e)) : ℂ))))]
  let sp (b : Bool) : ℂ := ProbabilityTheory.isingSpin b
  have hinner (p : (Bool × Bool) × (Bool × Bool)) :
      (∑ q : (Bool × Bool) × (Bool × Bool), ∏ e : Fin 12,
          (1 + cubeEdgeWeight Yu Yd Ys Ysu Ysd e *
            ((ProbabilityTheory.isingSpin (fin8Tuple (p, q) (cubeSrc e)) : ℂ) *
              (ProbabilityTheory.isingSpin (fin8Tuple (p, q) (cubeTgt e)) : ℂ)))) =
        (∑ b, (1 + (Ys * sp p.2.1) * sp b) * (1 + (Ysu * sp p.1.1) * sp b) *
            (1 + (Ysd * sp p.1.2) * sp b)) *
          (∑ b, (1 + (Ys * sp p.2.2) * sp b) * (1 + (Ysu * sp p.1.1) * sp b) *
            (1 + (Ysd * sp p.1.2) * sp b)) *
          (∑ b, (1 + (Yu * sp p.1.1) * sp b) * (1 + (Ysu * sp p.2.1) * sp b) *
            (1 + (Ysu * sp p.2.2) * sp b)) *
          (∑ b, (1 + (Yd * sp p.1.2) * sp b) * (1 + (Ysd * sp p.2.1) * sp b) *
            (1 + (Ysd * sp p.2.2) * sp b)) := by
    rw [← sum_prod_four_bool]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [prod_fin12]; dsimp only [sp, fin8Tuple, cubeSrc, cubeTgt, cubeEdgeWeight]; ring
  rw [Fintype.sum_prod_type]; simp_rw [hinner]; dsimp only [sp]
  simp_rw [sum_bool_three_isingSpin, Fintype.sum_prod_type, Fintype.sum_bool,
    ProbabilityTheory.isingSpin_true, ProbabilityTheory.isingSpin_false,
    Complex.ofReal_neg, Complex.ofReal_one, cubeLoopPoly5_def]; ring

/-- Evaluation of `loopPolynomial cubeGraph w` for any weight matching `cubeEdgeWeight`. -/
theorem loopPolynomial_cubeGraph_of_weights (w : E(cubeGraph) → ℂ) (Yu Yd Ys Ysu Ysd : ℂ)
    (hw : ∀ e : E(cubeGraph), w e = cubeEdgeWeight Yu Yd Ys Ysu Ysd e.1) :
    loopPolynomial cubeGraph w = cubeLoopPoly5 Yu Yd Ys Ysu Ysd := by
  rw [show w = fun e ↦ cubeEdgeWeight Yu Yd Ys Ysu Ysd e.1 from funext hw,
    loopPolynomial_cubeGraph_five]

/-- Homogeneous loop polynomial $P_{\mathrm{cube}}[Y] = 1 + 6Y^4 + 16Y^6 + 9Y^8$ (line 1410). -/
def cubeHomoLoopPoly (Y : ℂ) : ℂ := 1 + 6 * Y ^ 4 + 16 * Y ^ 6 + 9 * Y ^ 8
theorem cubeHomoLoopPoly_def (Y : ℂ) :
    cubeHomoLoopPoly Y = 1 + 6 * Y ^ 4 + 16 * Y ^ 6 + 9 * Y ^ 8 := by rfl
@[simp, grind =] theorem cubeLoopPoly5_const (Y : ℂ) :
    cubeLoopPoly5 Y Y Y Y Y = cubeHomoLoopPoly Y := by
  rw [cubeLoopPoly5_def, cubeHomoLoopPoly_def]; ring
/-- Homogeneous loop polynomial of `cubeGraph`. -/
theorem loopPolynomial_cubeGraph_const (Y : ℂ) :
    loopPolynomial cubeGraph (fun _ ↦ Y) = cubeHomoLoopPoly Y := by
  rw [← cubeLoopPoly5_const Y, ← loopPolynomial_cubeGraph_five Y Y Y Y Y]
  congr 1; ext e; rw [cubeEdgeWeight_const]

/-! ### 2. Double-Pyramidal (Octahedral) Graph `doublePyramidGraph` -/

/-- Source vertex of each link of `doublePyramidGraph` ($K_{2,2,2}$, opposite pairs `(0,3)`,
`(1,4)`, `(2,5)`). -/
def dpSrc : Fin 12 → Fin 6
  | 0 | 1 | 2 | 3 => 0 | 4 | 5 | 6 | 7 => 3 | 8 => 1 | 9 => 2 | 10 => 4 | 11 => 5
/-- Target vertex of each link of `doublePyramidGraph`. -/
def dpTgt : Fin 12 → Fin 6
  | 0 | 4 => 1 | 1 | 5 => 2 | 2 | 6 => 4 | 3 | 7 => 5 | 8 => 2 | 9 => 4 | 10 => 5 | 11 => 1
/-- Unordered endpoint pair in `Sym2 (Fin 6)` of each link `e : Fin 12` of `doublePyramidGraph`. -/
def dpEnds (e : Fin 12) : Sym2 (Fin 6) := s(dpSrc e, dpTgt e)

/-- Octahedral (double-pyramidal) multigraph $K_{2,2,2}$ on `Fin 6` and `Fin 12` (Figure 10). -/
def doublePyramidGraph : Graph (Fin 6) (Fin 12) := finLinkGraph dpSrc dpTgt

@[simp, grind =] theorem vertexSet_doublePyramidGraph : V(doublePyramidGraph) = Set.univ := by rfl
@[simp, grind =] theorem edgeSet_doublePyramidGraph : E(doublePyramidGraph) = Set.univ := by rfl
theorem doublePyramidGraph_isLink_src_tgt (e : Fin 12) :
    doublePyramidGraph.IsLink e (dpSrc e) (dpTgt e) := by rfl
/-- Finite vertex-set instance on `V(doublePyramidGraph)`. -/
instance instFintypeVertexSetDoublePyramidGraph : Fintype V(doublePyramidGraph) :=
  inferInstanceAs (Fintype (Set.univ : Set (Fin 6)))
/-- Finite edge-set instance on `E(doublePyramidGraph)`. -/
instance instFintypeEdgeSetDoublePyramidGraph : Fintype E(doublePyramidGraph) :=
  inferInstanceAs (Fintype (Set.univ : Set (Fin 12)))
/-- `doublePyramidGraph` has no self-loops. -/
instance instLooplessDoublePyramidGraph : doublePyramidGraph.Loopless where
  not_isLoopAt := by change ∀ (e : Fin 12) (x : Fin 6), s(x, x) ≠ dpEnds e; decide
private lemma dpEnds_injective : Function.Injective dpEnds := by decide
/-- `doublePyramidGraph` has no parallel edges. -/
instance instSimpleDoublePyramidGraph : doublePyramidGraph.Simple where
  eq_of_isLink _ _ _ _ he hf := dpEnds_injective (Eq.trans (Eq.symm he) hf)
/-- The octahedral graph `doublePyramidGraph` is $4$-regular ($4$-valent). -/
theorem doublePyramidGraph_isRegularOfDegree : doublePyramidGraph.IsRegularOfDegree 4 := by
  rw [doublePyramidGraph.isRegularOfDegree_iff_incidenceCount_eq
    (fun x _ ↦ doublePyramidGraph.finite_incidenceSet x)]
  rintro x -; rw [show doublePyramidGraph = finLinkGraph dpSrc dpTgt from rfl,
    finLinkGraph_incidenceCount]; fin_cases x <;> decide

/-- Involution on `Fin 6` mapping the antipodal pairs `(0, 3)`, `(1, 4)`, `(2, 5)` of
`doublePyramidGraph` to the antipodal pairs `(0, 5)`, `(1, 4)`, `(2, 3)` (`u + v = 5`) of
`SimpleGraph.octahedronGraph`. -/
def dpToOctFun : Fin 6 → Fin 6
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 5 | 4 => 4 | 5 => 3

/-- Vertex bijection `Fin 6 ≃ Fin 6` identifying `doublePyramidGraph` with
`SimpleGraph.octahedronGraph`. -/
def dpToOct : Fin 6 ≃ Fin 6 where
  toFun := dpToOctFun
  invFun := dpToOctFun
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

private lemma dpEdge_adj_octahedron (e : Fin 12) :
    SimpleGraph.octahedronGraph.Adj (dpToOct (dpSrc e)) (dpToOct (dpTgt e)) := by
  revert e; decide

private lemma exists_dpEdge_of_octahedron_adj {u w : Fin 6}
    (h : SimpleGraph.octahedronGraph.Adj (dpToOct u) (dpToOct w)) :
    ∃ e : Fin 12, s(u, w) = dpEnds e := by
  revert u w h; decide

/-- Explicit multigraph isomorphism between `doublePyramidGraph` and the canonical octahedral
graph `Graph.ofSimpleGraph SimpleGraph.octahedronGraph`. -/
noncomputable def doublePyramidGraphIsoOctahedron :
    doublePyramidGraph.Iso (Graph.ofSimpleGraph SimpleGraph.octahedronGraph) := by
  have hdo (v : Fin 6) : dpToOct (dpToOct.symm v) = v := dpToOct.right_inv v
  have hinj : Function.Injective dpToOct := dpToOct.injective
  let f : E(doublePyramidGraph) → E(Graph.ofSimpleGraph SimpleGraph.octahedronGraph) := fun e ↦
    ⟨Sym2.map dpToOct (dpEnds e.1), dpEdge_adj_octahedron e.1⟩
  have hf_inj : Function.Injective f := fun _ _ h ↦
    Subtype.ext <| dpEnds_injective (Sym2.map.injective hinj (congrArg Subtype.val h))
  have hf_surj : Function.Surjective f := by
    rintro ⟨z, hz⟩; refine Sym2.ind (fun x y hxy ↦ ?_) z hz
    have hadj : SimpleGraph.octahedronGraph.Adj x y := hxy
    rw [← hdo x, ← hdo y] at hadj
    obtain ⟨e, he⟩ := exists_dpEdge_of_octahedron_adj hadj
    refine ⟨⟨e, trivial⟩, Subtype.ext ?_⟩
    change Sym2.map dpToOct (dpEnds e) = s(x, y)
    rw [← he]; exact congrArg₂ (fun a b ↦ s(a, b)) (hdo x) (hdo y)
  refine { vertexEquiv := (Equiv.Set.univ (Fin 6)).trans
             (dpToOct.trans (Equiv.Set.univ (Fin 6)).symm)
           edgeEquiv := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
           map_isLink_iff := fun e x y ↦ ?_ }
  change (Sym2.map dpToOct (dpEnds e.1) = Sym2.map dpToOct s(x.1, y.1) ∧
      Sym2.map dpToOct (dpEnds e.1) ∈ SimpleGraph.octahedronGraph.edgeSet) ↔
    s(x.1, y.1) = dpEnds e.1
  rw [(Sym2.map.injective hinj).eq_iff, eq_comm]; exact ⟨And.left, fun h ↦ ⟨h, (f e).2⟩⟩

/-- Homogeneous loop polynomial $P_{\mathrm{doubleP}}[\mathcal{Y}]$ (lines 1388–1391). -/
def doublePyramidHomoLoopPoly (𝒴 : ℂ) : ℂ :=
  (1 + 𝒴) ^ 4 * (1 + 𝒴 ^ 2) ^ 2 * (1 - 4 * 𝒴 + 8 * 𝒴 ^ 2 - 4 * 𝒴 ^ 3 + 𝒴 ^ 4)
theorem doublePyramidHomoLoopPoly_def (𝒴 : ℂ) :
    doublePyramidHomoLoopPoly 𝒴 =
      (1 + 𝒴) ^ 4 * (1 + 𝒴 ^ 2) ^ 2 * (1 - 4 * 𝒴 + 8 * 𝒴 ^ 2 - 4 * 𝒴 ^ 3 + 𝒴 ^ 4) := by rfl

private def fin6Tuple (p : ((Bool × Bool) × (Bool × Bool)) × (Bool × Bool)) : Fin 6 → Bool
  | 0 => p.2.1 | 1 => p.1.1.1 | 2 => p.1.1.2 | 3 => p.2.2 | 4 => p.1.2.1 | 5 => p.1.2.2
private def fin6EquatorialEquiv :
    ((Bool × Bool) × (Bool × Bool)) × (Bool × Bool) ≃ (Fin 6 → Bool) where
  toFun := fin6Tuple
  invFun σ := (((σ 1, σ 2), (σ 4, σ 5)), (σ 0, σ 3))
  left_inv _ := rfl
  right_inv σ := by ext i; fin_cases i <;> rfl
private lemma sum_fin6_bool {inst : Fintype (Fin 6 → Bool)} (G : (Fin 6 → Bool) → ℂ) :
    (@Finset.univ (Fin 6 → Bool) inst).sum G =
      ∑ pq : ((Bool × Bool) × (Bool × Bool)) × (Bool × Bool), G (fin6Tuple pq) := by
  rw [Subsingleton.elim inst inferInstance]; exact (fin6EquatorialEquiv.sum_comp G).symm
private lemma sum_prod_two_bool (f : Bool → ℂ) (c : ℂ) :
    (∑ q : Bool × Bool, f q.1 * f q.2 * c) = (f true + f false) ^ 2 * c := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]; ring
/-- Homogeneous loop polynomial of `doublePyramidGraph`. -/
theorem loopPolynomial_doublePyramidGraph_const (𝒴 : ℂ) :
    loopPolynomial doublePyramidGraph (fun _ ↦ 𝒴) = doublePyramidHomoLoopPoly 𝒴 := by
  rw [loopPolynomial_eq_inv_two_pow_sum_univ doublePyramidGraph vertexSet_doublePyramidGraph
    edgeSet_doublePyramidGraph dpSrc dpTgt doublePyramidGraph_isLink_src_tgt (fun _ ↦ 𝒴),
    Fintype.card_fin, inv_mul_eq_iff_eq_mul₀ (by norm_num : (2 : ℂ) ^ 6 ≠ 0),
    sum_fin6_bool (fun σ ↦ ∏ e : Fin 12, (1 + 𝒴 *
      ((ProbabilityTheory.isingSpin (σ (dpSrc e)) : ℂ) *
        (ProbabilityTheory.isingSpin (σ (dpTgt e)) : ℂ))))]
  let sp (b : Bool) : ℂ := ProbabilityTheory.isingSpin b
  let f (p : (Bool × Bool) × (Bool × Bool)) (b : Bool) : ℂ :=
    (1 + 𝒴 * (sp b * sp p.1.1)) * (1 + 𝒴 * (sp b * sp p.1.2)) *
      (1 + 𝒴 * (sp b * sp p.2.1)) * (1 + 𝒴 * (sp b * sp p.2.2))
  have hinner (p : (Bool × Bool) × (Bool × Bool)) :
      (∑ q : Bool × Bool, ∏ e : Fin 12,
          (1 + 𝒴 * ((ProbabilityTheory.isingSpin (fin6Tuple (p, q) (dpSrc e)) : ℂ) *
            (ProbabilityTheory.isingSpin (fin6Tuple (p, q) (dpTgt e)) : ℂ)))) =
        (f p true + f p false) ^ 2 *
          ((1 + 𝒴 * (sp p.1.1 * sp p.1.2)) * (1 + 𝒴 * (sp p.1.2 * sp p.2.1)) *
            (1 + 𝒴 * (sp p.2.1 * sp p.2.2)) * (1 + 𝒴 * (sp p.2.2 * sp p.1.1))) := by
    rw [← sum_prod_two_bool (f p)]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [prod_fin12]; dsimp only [f, sp, fin6Tuple, dpSrc, dpTgt]; ring
  rw [Fintype.sum_prod_type]; simp_rw [hinner]; dsimp only [f, sp]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, ProbabilityTheory.isingSpin_true,
    ProbabilityTheory.isingSpin_false, Complex.ofReal_neg, Complex.ofReal_one,
    doublePyramidHomoLoopPoly_def]; ring

/-! ### 3. Regular 3D Cube & Octahedron Couplings, Root Classifications, and KW Duality -/

private lemma sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
private lemma csqrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two, Complex.ofReal_ofNat]
private lemma csqrt2_fourth : (Real.sqrt 2 : ℂ) ^ 4 = 4 := by
  rw [show 4 = 2 + 2 from rfl, pow_add, csqrt2_sq]; norm_num
private lemma cI_fourth : Complex.I ^ 4 = 1 := by
  rw [show 4 = 2 + 2 from rfl, pow_add, Complex.I_sq]; norm_num
private lemma csqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr zero_lt_two)

private theorem tan_pi_div_eight : Real.tan (Real.pi / 8) = Real.sqrt 2 - 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos_pos : 0 < Real.cos (Real.pi / 8) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h2 : (2 : ℝ) * (Real.pi / 8) = Real.pi / 4 := by ring
  have hsin : 2 * Real.sin (Real.pi / 8) * Real.cos (Real.pi / 8) = Real.sqrt 2 / 2 := by
    rw [← Real.sin_two_mul, h2, Real.sin_pi_div_four]
  have hcos : 2 * Real.cos (Real.pi / 8) ^ 2 = 1 + Real.sqrt 2 / 2 := by
    have hc := Real.cos_two_mul (Real.pi / 8); rw [h2, Real.cos_pi_div_four] at hc; linarith
  have htan_mul : Real.tan (Real.pi / 8) * (1 + Real.sqrt 2 / 2) = Real.sqrt 2 / 2 := by
    rw [← hcos, ← hsin, Real.tan_eq_sin_div_cos]; field_simp [hcos_pos.ne']
  have hrhs : (Real.sqrt 2 - 1) * (1 + Real.sqrt 2 / 2) = Real.sqrt 2 / 2 := by
    linear_combination (1 / 2 : ℝ) * Real.sq_sqrt zero_le_two
  exact mul_right_cancel₀ (by positivity) (htan_mul.trans hrhs.symm)
/-- Exact value $\tan(3\pi/8) = \sqrt{2} + 1$. -/
theorem tan_three_pi_div_eight : Real.tan (3 * Real.pi / 8) = Real.sqrt 2 + 1 := by
  have hprod : (Real.sqrt 2 - 1) * (Real.sqrt 2 + 1) = 1 := by
    linear_combination Real.sq_sqrt zero_le_two
  rw [show 3 * Real.pi / 8 = Real.pi / 2 - Real.pi / 8 by ring, Real.tan_pi_div_two_sub,
    tan_pi_div_eight, inv_eq_iff_eq_inv]; exact eq_inv_of_mul_eq_one_left hprod
/-- The critical square-lattice coupling $\sqrt{2} - 1$ is fixed by `kramersWannier` (line 1384). -/
theorem kramersWannier_sqrt_two_sub_one :
    kramersWannier ((Real.sqrt 2 - 1 : ℝ) : ℂ) = ((Real.sqrt 2 - 1 : ℝ) : ℂ) := by
  have h1 : (1 : ℂ) + ((Real.sqrt 2 - 1 : ℝ) : ℂ) ≠ 0 := by
    rw [show (1 : ℂ) + ((Real.sqrt 2 - 1 : ℝ) : ℂ) = (Real.sqrt 2 : ℂ) by push_cast; ring]
    exact csqrt2_ne
  rw [kramersWannier_eq_self_iff h1]; push_cast; linear_combination csqrt2_sq
/-- Complex eighth root of unity $\exp(i\pi/4) = (1 + i)/\sqrt{2}$. -/
theorem exp_I_pi_div_four :
    Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) = (1 + Complex.I) / (Real.sqrt 2 : ℂ) := by
  rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four, eq_div_iff csqrt2_ne]
  push_cast; linear_combination ((1 + Complex.I) / 2) * csqrt2_sq

/-- Geometric Ising coupling $\mathcal{Y}^{(0)} = \frac{1 + i}{\sqrt{2}}(\sqrt{2} - 1)$ of the
regular three-dimensional cube (equations (1379–1382)). -/
noncomputable def regularCubeCoupling : ℂ :=
  ((1 + Complex.I) / (Real.sqrt 2 : ℂ)) * ((Real.sqrt 2 - 1 : ℝ) : ℂ)
theorem regularCubeCoupling_def :
    regularCubeCoupling =
      ((1 + Complex.I) / (Real.sqrt 2 : ℂ)) * ((Real.sqrt 2 - 1 : ℝ) : ℂ) := by rfl
theorem regularCubeCoupling_eq_exp_mul_tan :
    regularCubeCoupling =
      Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) * (Real.tan (Real.pi / 8) : ℂ) := by
  rw [regularCubeCoupling_def, exp_I_pi_div_four, tan_pi_div_eight]
private lemma regularCubeCoupling_eq_half :
    regularCubeCoupling = (1 + Complex.I) * (2 - (Real.sqrt 2 : ℂ)) / 2 := by
  rw [regularCubeCoupling_def]; field_simp [csqrt2_ne]; push_cast
  ring_nf; simp only [csqrt2_sq]; ring

/-- Companion root $\mathcal{Y}^{(1)} = \frac{(1 + i)(\sqrt{2} + 1)}{\sqrt{2}}$
(lines 1395–1400). -/
noncomputable def regularCubeCompanionRoot : ℂ :=
  ((1 + Complex.I) * ((Real.sqrt 2 + 1 : ℝ) : ℂ)) / (Real.sqrt 2 : ℂ)
theorem regularCubeCompanionRoot_def :
    regularCubeCompanionRoot =
      ((1 + Complex.I) * ((Real.sqrt 2 + 1 : ℝ) : ℂ)) / (Real.sqrt 2 : ℂ) := by rfl
theorem regularCubeCompanionRoot_eq_exp_mul_tan :
    regularCubeCompanionRoot =
      Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) * (Real.tan (3 * Real.pi / 8) : ℂ) := by
  rw [regularCubeCompanionRoot_def, exp_I_pi_div_four, tan_three_pi_div_eight, div_mul_eq_mul_div]
private lemma regularCubeCompanionRoot_eq_half :
    regularCubeCompanionRoot = (1 + Complex.I) * (2 + (Real.sqrt 2 : ℂ)) / 2 := by
  rw [regularCubeCompanionRoot_def]; field_simp [csqrt2_ne]; push_cast
  ring_nf; simp only [csqrt2_sq]; ring
/-- Inversion-conjugation relation $\mathcal{Y}^{(1)} = (\overline{\mathcal{Y}^{(0)}})^{-1}$. -/
theorem regularCubeCompanionRoot_eq_inv_star :
    regularCubeCompanionRoot = (star regularCubeCoupling)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [regularCubeCompanionRoot_eq_half, regularCubeCoupling_eq_half]
  simp only [star_div₀, star_mul', star_add, star_sub, star_one, Complex.star_def,
    Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  ring_nf; simp only [csqrt2_sq, Complex.I_sq]; ring

/-- The 8 vertices `(±1, ±1, ±1)` of the regular cube $[-1, 1]^3$ in `EuclideanSpace ℝ (Fin 3)`. -/
def regularCubeVertex : Fin 8 → EuclideanSpace ℝ (Fin 3)
  | 0 => vec3 1 (-1) 1    | 1 => vec3 1 1 1     | 2 => vec3 (-1) 1 1    | 3 => vec3 (-1) (-1) 1
  | 4 => vec3 1 (-1) (-1) | 5 => vec3 1 1 (-1)  | 6 => vec3 (-1) 1 (-1) | 7 => vec3 (-1) (-1) (-1)
/-- Circumcenter `(0, 0, 1)` of the top square face `z = 1` of $[-1, 1]^3$. -/
def regularCubeTopCenter : EuclideanSpace ℝ (Fin 3) := vec3 0 0 1

/-- All four vertices `0, 1, 2, 3` of the top square face lie on the circle of radius $\sqrt{2}$
around `regularCubeTopCenter`, and edge `(0, 1)` subtends central angle $\pi / 2$. -/
theorem regularCube_topFace_inscribed_and_central_angle :
    dist (regularCubeVertex 0) regularCubeTopCenter = Real.sqrt 2 ∧
      dist (regularCubeVertex 1) regularCubeTopCenter = Real.sqrt 2 ∧
      dist (regularCubeVertex 2) regularCubeTopCenter = Real.sqrt 2 ∧
      dist (regularCubeVertex 3) regularCubeTopCenter = Real.sqrt 2 ∧
      ∠ (regularCubeVertex 0) regularCubeTopCenter (regularCubeVertex 1) = Real.pi / 2 := by
  refine ⟨by rw [regularCubeVertex, regularCubeTopCenter, dist_vec3]; norm_num,
    by rw [regularCubeVertex, regularCubeTopCenter, dist_vec3]; norm_num,
    by rw [regularCubeVertex, regularCubeTopCenter, dist_vec3]; norm_num,
    by rw [regularCubeVertex, regularCubeTopCenter, dist_vec3]; norm_num, ?_⟩
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, regularCubeVertex, regularCubeVertex,
    regularCubeTopCenter, vec3_sub, vec3_sub,
    ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two, inner_vec3]; norm_num

private lemma angle_eq_pi_div_four_of_inner_norms {P Q R : EuclideanSpace ℝ (Fin 3)}
    (hin : ⟪P - Q, R - Q⟫_ℝ = 4) (hn1 : ‖P - Q‖ ^ 2 = 8) (hn2 : ‖R - Q‖ ^ 2 = 4) :
    ∠ P Q R = Real.pi / 4 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hs0 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  have hnorm1 : ‖P - Q‖ = 2 * Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), hn1,
      show (8 : ℝ) = (2 * Real.sqrt 2) ^ 2 by ring_nf; rw [hsq]; ring, Real.sqrt_sq (by positivity)]
  have hnorm2 : ‖R - Q‖ = 2 := by rw [← Real.sqrt_sq (norm_nonneg _), hn2, sqrt_four]
  apply Real.injOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [Real.cos_pi_div_four, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
    InnerProductGeometry.cos_angle, hin, hnorm1, hnorm2]; field_simp [hs0]; ring_nf; rw [hsq]; ring

/-- Genuine 3D verification on adjacent square faces `(0, 1, 2, 3)` and `(1, 0, 4, 5)` of the
regular cube: convex fold, signed dihedral angle $\pi/2$, opposite angles $\pi/4$, and
`circlePatternCoupling = edgeGeometricCoupling = regularCubeCoupling`. -/
theorem edgeGeometricCoupling_regularCube :
    0 < dihedralTripleProduct (regularCubeVertex 0) (regularCubeVertex 1)
        (regularCubeVertex 2) (regularCubeVertex 4) ∧
      signedDihedralAngle (regularCubeVertex 0) (regularCubeVertex 1)
        (regularCubeVertex 2) (regularCubeVertex 4) = Real.pi / 2 ∧
      ∠ (regularCubeVertex 0) (regularCubeVertex 2) (regularCubeVertex 1) = Real.pi / 4 ∧
      ∠ (regularCubeVertex 1) (regularCubeVertex 4) (regularCubeVertex 0) = Real.pi / 4 ∧
      circlePatternCoupling (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) = regularCubeCoupling ∧
      edgeGeometricCoupling (regularCubeVertex 0) (regularCubeVertex 1)
        (regularCubeVertex 2) (regularCubeVertex 4) = regularCubeCoupling := by
  have hN1 : triangleNormal (regularCubeVertex 0) (regularCubeVertex 1) (regularCubeVertex 2) =
      vec3 0 0 2 := by dsimp only [regularCubeVertex]; rw [triangleNormal_vec3, vec3_inj]; norm_num
  have hN2 : triangleNormal (regularCubeVertex 1) (regularCubeVertex 0) (regularCubeVertex 4) =
      vec3 2 0 0 := by dsimp only [regularCubeVertex]; rw [triangleNormal_vec3, vec3_inj]; norm_num
  have hT : dihedralTripleProduct (regularCubeVertex 0) (regularCubeVertex 1)
      (regularCubeVertex 2) (regularCubeVertex 4) = 8 := by
    rw [dihedralTripleProduct_def, hN1, hN2, regularCubeVertex, regularCubeVertex, vec3_sub,
      cross3_vec3, inner_vec3]; norm_num
  have hθ : signedDihedralAngle (regularCubeVertex 0) (regularCubeVertex 1)
      (regularCubeVertex 2) (regularCubeVertex 4) = Real.pi / 2 := by
    rw [signedDihedralAngle_of_nonneg (by linarith), unsignedDihedralAngle_def, hN1, hN2,
      ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two, inner_vec3]; norm_num
  have hang1 : ∠ (regularCubeVertex 0) (regularCubeVertex 2) (regularCubeVertex 1) = Real.pi / 4 :=
    angle_eq_pi_div_four_of_inner_norms
      (by dsimp only [regularCubeVertex]; rw [vec3_sub, vec3_sub, inner_vec3]; norm_num)
      (by dsimp only [regularCubeVertex]; rw [vec3_sub, norm_sq_vec3]; norm_num)
      (by dsimp only [regularCubeVertex]; rw [vec3_sub, norm_sq_vec3]; norm_num)
  have hang2 : ∠ (regularCubeVertex 1) (regularCubeVertex 4) (regularCubeVertex 0) = Real.pi / 4 :=
    angle_eq_pi_div_four_of_inner_norms
      (by dsimp only [regularCubeVertex]; rw [vec3_sub, vec3_sub, inner_vec3]; norm_num)
      (by dsimp only [regularCubeVertex]; rw [vec3_sub, norm_sq_vec3]; norm_num)
      (by dsimp only [regularCubeVertex]; rw [vec3_sub, norm_sq_vec3]; norm_num)
  have hcp : circlePatternCoupling (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) =
      regularCubeCoupling := by
    have htan_nonneg : 0 ≤ Real.tan (Real.pi / 8) := by
      rw [tan_pi_div_eight]; linarith [Real.sqrt_one ▸ Real.sqrt_le_sqrt one_le_two]
    rw [circlePatternCoupling_def, regularCubeCoupling_eq_exp_mul_tan,
      show (Real.pi / 2) / 2 = Real.pi / 4 by ring,
      show (Real.pi / 2) / 4 = Real.pi / 8 by ring, Real.sqrt_mul_self htan_nonneg]
  refine ⟨by linarith, hθ, hang1, hang2, hcp, ?_⟩
  rw [edgeGeometricCoupling_def, hθ, hang1, hang2,
    geometricCoupling_eq_circlePatternCoupling (ψs := Real.pi / 2) (ψt := Real.pi / 2)
      (by ring) (by ring), hcp]

/-- Linear factorization of $1 - 4\mathcal{Y} + 8\mathcal{Y}^2 - 4\mathcal{Y}^3 + \mathcal{Y}^4$
over $\mathbb{C}$ (lines 1393–1400). -/
theorem doublePyramid_quartic_factorization (𝒴 : ℂ) :
    1 - 4 * 𝒴 + 8 * 𝒴 ^ 2 - 4 * 𝒴 ^ 3 + 𝒴 ^ 4 =
      (𝒴 - regularCubeCoupling) * (𝒴 - star regularCubeCoupling) *
        (𝒴 - regularCubeCompanionRoot) * (𝒴 - star regularCubeCompanionRoot) := by
  rw [regularCubeCoupling_eq_half, regularCubeCompanionRoot_eq_half]
  simp only [star_div₀, star_mul', star_add, star_sub, star_one, Complex.star_def,
    Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  ring_nf; simp only [csqrt2_sq, csqrt2_fourth, Complex.I_sq, cI_fourth]; ring
/-- Complete root classification of `doublePyramidHomoLoopPoly 𝒴 = 0` (lines 1393–1401). -/
theorem doublePyramidHomoLoopPoly_eq_zero_iff (𝒴 : ℂ) :
    doublePyramidHomoLoopPoly 𝒴 = 0 ↔
      𝒴 = -1 ∨ 𝒴 = Complex.I ∨ 𝒴 = -Complex.I ∨
        𝒴 = regularCubeCoupling ∨ 𝒴 = star regularCubeCoupling ∨
        𝒴 = regularCubeCompanionRoot ∨ 𝒴 = star regularCubeCompanionRoot := by
  have hquad : 1 + 𝒴 ^ 2 = (𝒴 - Complex.I) * (𝒴 + Complex.I) := by ring_nf; rw [Complex.I_sq]; ring
  rw [doublePyramidHomoLoopPoly_def, hquad, doublePyramid_quartic_factorization]
  simp only [mul_eq_zero, pow_eq_zero_iff', Ne, OfNat.ofNat_ne_zero, not_false_eq_true, and_true,
    sub_eq_zero]
  have h1 : 1 + 𝒴 = 0 ↔ 𝒴 = -1 := ⟨fun h ↦ by linear_combination h, fun h ↦ by rw [h]; ring⟩
  have h2 : 𝒴 + Complex.I = 0 ↔ 𝒴 = -Complex.I :=
    ⟨fun h ↦ by linear_combination h, fun h ↦ by rw [h]; ring⟩
  rw [h1, h2]; tauto
/-- `regularCubeCoupling` is an exact zero of `loopPolynomial doublePyramidGraph`. -/
theorem loopPolynomial_doublePyramidGraph_regularCubeCoupling :
    loopPolynomial doublePyramidGraph (fun _ ↦ regularCubeCoupling) = 0 := by
  rw [loopPolynomial_doublePyramidGraph_const, doublePyramidHomoLoopPoly_eq_zero_iff]; tauto
/-- Geometric Ising coupling $Y^{(0)} = \frac{1}{3}(\sqrt{2} + i)$ of the regular octahedron. -/
noncomputable def regularOctahedronCoupling : ℂ := ((Real.sqrt 2 : ℂ) + Complex.I) / 3
theorem regularOctahedronCoupling_def :
    regularOctahedronCoupling = ((Real.sqrt 2 : ℂ) + Complex.I) / 3 := by rfl
/-- The six 3D vertices `(A, B, C, D, E, F)` of the regular octahedron of side length $2$. -/
noncomputable def octVertex : Fin 6 → EuclideanSpace ℝ (Fin 3)
  | 0 => vec3 0 0 0 | 1 => vec3 0 0 2 | 2 => vec3 2 0 2
  | 3 => vec3 2 0 0 | 4 => vec3 1 (Real.sqrt 2) 1 | 5 => vec3 1 (-Real.sqrt 2) 1
private lemma equilateral_angle_and_tan_half {P Q R : EuclideanSpace ℝ (Fin 3)} {L : ℝ}
    (hL : 0 < L) (hPQ : dist P Q = L) (hQR : dist Q R = L) (hPR : dist P R = L) :
    ∠ P Q R = Real.pi / 3 ∧ Real.tan (∠ P Q R / 2) = 1 / Real.sqrt 3 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hcos : Real.cos (∠ P Q R) = 1 / 2 := by
    have hlc := EuclideanGeometry.law_cos P Q R; rw [dist_comm R Q, hPQ, hQR, hPR] at hlc
    exact mul_left_cancel₀ (show 2 * L * L ≠ 0 by positivity) (by linarith)
  have hang : ∠ P Q R = Real.pi / 3 := by
    apply Real.injOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩; rw [hcos, Real.cos_pi_div_three]
  refine ⟨hang, ?_⟩
  have hnot_col : ¬Collinear ℝ ({Q, P, R} : Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [Set.insert_comm Q P {R}, EuclideanGeometry.collinear_iff_eq_or_eq_or_sin_eq_zero,
      hang, Real.sin_pi_div_three]
    rintro (rfl | rfl | hsin0)
    · rw [dist_self] at hPQ; linarith
    · rw [dist_self] at hQR; linarith
    · exact absurd hsin0 (by positivity)
  rw [tan_half_angle_eq_sqrt_side_lengths hnot_col, dist_comm Q P, hPQ, hQR, hPR,
    show (L ^ 2 - (L - L) ^ 2) / ((L + L) ^ 2 - L ^ 2) = (1 / Real.sqrt 3) ^ 2 by
      field_simp [hL.ne', hs3]; ring_nf; rw [hsq3], Real.sqrt_sq (by positivity)]

private lemma edgeGeometricCoupling_of_equilateral_arccos_third
    {P Q R S : EuclideanSpace ℝ (Fin 3)} {L : ℝ} (hL : 0 < L)
    (hPQ : dist P Q = L) (hPR : dist P R = L) (hQR : dist Q R = L)
    (hQS : dist Q S = L) (hPS : dist P S = L) (hT : 0 < dihedralTripleProduct P Q R S)
    (hcos : Real.cos (signedDihedralAngle P Q R S) = 1 / 3) :
    ∠ P R Q = Real.pi / 3 ∧ ∠ Q S P = Real.pi / 3 ∧
      edgeGeometricCoupling P Q R S = regularOctahedronCoupling := by
  have hRQ : dist R Q = L := by rwa [dist_comm]
  have hSP : dist S P = L := by rwa [dist_comm]
  have hQP : dist Q P = L := by rwa [dist_comm]
  obtain ⟨hang1, htan1⟩ := equilateral_angle_and_tan_half hL hPR hRQ hPQ
  obtain ⟨hang2, htan2⟩ := equilateral_angle_and_tan_half hL hQS hSP hQP
  refine ⟨hang1, hang2, ?_⟩
  have hcos_u : Real.cos (unsignedDihedralAngle P Q R S) = 1 / 3 := by
    rwa [signedDihedralAngle_of_nonneg hT.le] at hcos
  rw [edgeGeometricCoupling_def, geometricCoupling_def, exp_I_half_signedDihedralAngle]
  simp only [hT.le, ↓reduceIte, hcos_u, htan1, htan2, Real.sqrt_mul_self (by positivity :
    (0 : ℝ) ≤ 1 / Real.sqrt 3), regularOctahedronCoupling_def]
  have hs3 : (Real.sqrt 3 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  rw [show Real.sqrt ((1 + 1 / 3 : ℝ) / 2) = Real.sqrt 2 / Real.sqrt 3 by
      rw [show (1 + 1 / 3 : ℝ) / 2 = (Real.sqrt 2 / Real.sqrt 3) ^ 2 by
        field_simp [hs3]; ring_nf; rw [hsq2, hsq3]; ring, Real.sqrt_sq (by positivity)],
    show Real.sqrt ((1 - 1 / 3 : ℝ) / 2) = 1 / Real.sqrt 3 by
      rw [show (1 - 1 / 3 : ℝ) / 2 = (1 / Real.sqrt 3) ^ 2 by
        field_simp [hs3]; ring_nf; rw [hsq3]; ring, Real.sqrt_sq (by positivity)]]
  have hs3C : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs3
  have hsq3C : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, hsq3, Complex.ofReal_ofNat]
  push_cast; field_simp [hs3C]; ring_nf; simp only [hsq3C]

private lemma oct_dist {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ}
    (h : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 + (z₁ - z₂) ^ 2 = 4) :
    dist (vec3 x₁ y₁ z₁) (vec3 x₂ y₂ z₂) = 2 := by rw [dist_vec3, h, sqrt_four]

private lemma cos_signedDihedralAngle_of_normals {P Q R S : EuclideanSpace ℝ (Fin 3)}
    {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ} (hN1 : triangleNormal P Q R = vec3 x₁ y₁ z₁)
    (hN2 : triangleNormal Q P S = vec3 x₂ y₂ z₂) (hn1 : x₁ ^ 2 + y₁ ^ 2 + z₁ ^ 2 = 3)
    (hn2 : x₂ ^ 2 + y₂ ^ 2 + z₂ ^ 2 = 3) (hin : x₁ * x₂ + y₁ * y₂ + z₁ * z₂ = 1) :
    Real.cos (signedDihedralAngle P Q R S) = 1 / 3 := by
  rw [cos_signedDihedralAngle, hN1, hN2, inner_vec3, norm_vec3, norm_vec3, hn1, hn2, hin,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- Genuine 3D verification across square-base edge `BC` (`octVertex 1` to `octVertex 2`) of the
regular octahedron: convex fold, dihedral cosine $1/3$, opposite angles $\pi/3$, and coupling
`regularOctahedronCoupling`. -/
theorem edgeGeometricCoupling_regularOctahedron_base :
    0 < dihedralTripleProduct (octVertex 1) (octVertex 2) (octVertex 4) (octVertex 5) ∧
      Real.cos (signedDihedralAngle (octVertex 1) (octVertex 2) (octVertex 4) (octVertex 5)) =
        1 / 3 ∧
      ∠ (octVertex 1) (octVertex 4) (octVertex 2) = Real.pi / 3 ∧
      ∠ (octVertex 2) (octVertex 5) (octVertex 1) = Real.pi / 3 ∧
      edgeGeometricCoupling (octVertex 1) (octVertex 2) (octVertex 4) (octVertex 5) =
        regularOctahedronCoupling := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hN1 : triangleNormal (octVertex 1) (octVertex 2) (octVertex 4) = vec3 0 1 (Real.sqrt 2) := by
    dsimp only [octVertex]; rw [triangleNormal_vec3, vec3_inj]; exact ⟨by ring, by ring, by ring⟩
  have hN2 : triangleNormal (octVertex 2) (octVertex 1) (octVertex 5) =
      vec3 0 (-1) (Real.sqrt 2) := by
    dsimp only [octVertex]; rw [triangleNormal_vec3, vec3_inj]; exact ⟨by ring, by ring, by ring⟩
  have hT : 0 < dihedralTripleProduct (octVertex 1) (octVertex 2) (octVertex 4) (octVertex 5) := by
    rw [dihedralTripleProduct_def, hN1, hN2, octVertex, octVertex, vec3_sub, cross3_vec3,
      inner_vec3]; linarith [Real.sqrt_pos.mpr zero_lt_two]
  have hcos := cos_signedDihedralAngle_of_normals hN1 hN2 (by linarith) (by linarith) (by linarith)
  obtain ⟨hang1, hang2, hedge⟩ := edgeGeometricCoupling_of_equilateral_arccos_third zero_lt_two
    (oct_dist (by norm_num)) (oct_dist (by linear_combination hsq2))
    (oct_dist (by linear_combination hsq2)) (oct_dist (by linear_combination hsq2))
    (oct_dist (by linear_combination hsq2)) hT hcos
  exact ⟨hT, hcos, hang1, hang2, hedge⟩

/-- Genuine 3D verification across pyramid side edge `BE` (`octVertex 1` to `octVertex 4`) of the
regular octahedron. -/
theorem edgeGeometricCoupling_regularOctahedron_side :
    0 < dihedralTripleProduct (octVertex 1) (octVertex 4) (octVertex 0) (octVertex 2) ∧
      Real.cos (signedDihedralAngle (octVertex 1) (octVertex 4) (octVertex 0) (octVertex 2)) =
        1 / 3 ∧
      ∠ (octVertex 1) (octVertex 0) (octVertex 4) = Real.pi / 3 ∧
      ∠ (octVertex 4) (octVertex 2) (octVertex 1) = Real.pi / 3 ∧
      edgeGeometricCoupling (octVertex 1) (octVertex 4) (octVertex 0) (octVertex 2) =
        regularOctahedronCoupling := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hN1 : triangleNormal (octVertex 1) (octVertex 4) (octVertex 0) =
      vec3 (-Real.sqrt 2) 1 0 := by
    dsimp only [octVertex]; rw [triangleNormal_vec3, vec3_inj]; exact ⟨by ring, by ring, by ring⟩
  have hN2 : triangleNormal (octVertex 4) (octVertex 1) (octVertex 2) = vec3 0 1 (Real.sqrt 2) := by
    dsimp only [octVertex]; rw [triangleNormal_vec3, vec3_inj]; exact ⟨by ring, by ring, by ring⟩
  have hT : 0 < dihedralTripleProduct (octVertex 1) (octVertex 4) (octVertex 0) (octVertex 2) := by
    rw [dihedralTripleProduct_def, hN1, hN2, octVertex, octVertex, vec3_sub, cross3_vec3,
      inner_vec3]
    have hval : (1 * Real.sqrt 2 - 0 * 1) * (1 - 0) +
        (0 * 0 - -Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt 2 - 0) +
        (-Real.sqrt 2 * 1 - 1 * 0) * (1 - 2) = 4 * Real.sqrt 2 := by
      ring_nf; rw [show Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 by rw [pow_succ, hsq2]]; ring
    linarith [Real.sqrt_pos.mpr zero_lt_two]
  have hcos := cos_signedDihedralAngle_of_normals hN1 hN2 (by linarith) (by linarith) (by norm_num)
  obtain ⟨hang1, hang2, hedge⟩ := edgeGeometricCoupling_of_equilateral_arccos_third zero_lt_two
    (oct_dist (by linear_combination hsq2)) (oct_dist (by norm_num))
    (oct_dist (by linear_combination hsq2)) (oct_dist (by linear_combination hsq2))
    (oct_dist (by norm_num)) hT hcos
  exact ⟨hT, hcos, hang1, hang2, hedge⟩

/-- Rational octic factorization $(Y^2 + 1)^2 (9Y^4 - 2Y^2 + 1)$ of `cubeHomoLoopPoly Y`. -/
theorem cubeHomoLoopPoly_rational_factorization (Y : ℂ) :
    cubeHomoLoopPoly Y = (Y ^ 2 + 1) ^ 2 * (9 * Y ^ 4 - 2 * Y ^ 2 + 1) := by
  rw [cubeHomoLoopPoly_def]; ring
/-- Complete octic factorization of `cubeHomoLoopPoly Y` over $\mathbb{C}$ (lines 1410–1413). -/
theorem cubeHomoLoopPoly_factorization (Y : ℂ) :
    cubeHomoLoopPoly Y =
      9 * (Y ^ 2 + 1) ^ 2 * (Y ^ 2 - regularOctahedronCoupling ^ 2) *
        (Y ^ 2 - (star regularOctahedronCoupling) ^ 2) := by
  rw [cubeHomoLoopPoly_rational_factorization, regularOctahedronCoupling_def]
  simp only [star_div₀, star_add, Complex.star_def, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  ring_nf; simp only [csqrt2_sq, csqrt2_fourth, Complex.I_sq, cI_fourth]; ring

/-- Complete root classification of `cubeHomoLoopPoly Y = 0` (line 1413). -/
theorem cubeHomoLoopPoly_eq_zero_iff (Y : ℂ) :
    cubeHomoLoopPoly Y = 0 ↔
      Y = Complex.I ∨ Y = -Complex.I ∨
        Y = regularOctahedronCoupling ∨ Y = -regularOctahedronCoupling ∨
        Y = star regularOctahedronCoupling ∨ Y = -star regularOctahedronCoupling := by
  have h1 : Y ^ 2 + 1 = (Y - Complex.I) * (Y + Complex.I) := by ring_nf; rw [Complex.I_sq]; ring
  have h2 : Y ^ 2 - regularOctahedronCoupling ^ 2 =
      (Y - regularOctahedronCoupling) * (Y + regularOctahedronCoupling) := by ring
  have h3 : Y ^ 2 - (star regularOctahedronCoupling) ^ 2 =
      (Y - star regularOctahedronCoupling) * (Y + star regularOctahedronCoupling) := by ring
  rw [cubeHomoLoopPoly_factorization, h1, h2, h3]
  simp only [mul_eq_zero, pow_eq_zero_iff', Ne, OfNat.ofNat_ne_zero, not_false_eq_true, and_true,
    false_or, sub_eq_zero]
  have neg_iff (a : ℂ) : Y + a = 0 ↔ Y = -a :=
    ⟨fun h ↦ by linear_combination h, fun h ↦ by rw [h]; ring⟩
  rw [neg_iff Complex.I, neg_iff regularOctahedronCoupling,
    neg_iff (star regularOctahedronCoupling)]; tauto

/-- `regularOctahedronCoupling` is an exact zero of `loopPolynomial cubeGraph`. -/
theorem loopPolynomial_cubeGraph_regularOctahedronCoupling :
    loopPolynomial cubeGraph (fun _ ↦ regularOctahedronCoupling) = 0 := by
  rw [loopPolynomial_cubeGraph_const, cubeHomoLoopPoly_eq_zero_iff]; tauto
/-- Negating the input of `kramersWannier` inverts its output. -/
theorem kramersWannier_neg (Y : ℂ) : kramersWannier (-Y) = (kramersWannier Y)⁻¹ := by
  rw [kramersWannier_def, kramersWannier_def, sub_neg_eq_add, inv_div]; ring_nf

/-- First Kramers–Wannier root-duality identity (equation (1417)). -/
theorem kramersWannier_regularOctahedronCoupling :
    kramersWannier regularOctahedronCoupling = star regularCubeCoupling := by
  have hden : (1 : ℂ) + regularOctahedronCoupling ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im h0; rw [regularOctahedronCoupling_def] at him; simp at him
  rw [kramersWannier_def, div_eq_iff hden, regularOctahedronCoupling_def,
    regularCubeCoupling_eq_half]
  simp only [star_div₀, star_mul', star_add, star_sub, star_one, Complex.star_def,
    Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  ring_nf; simp only [csqrt2_sq, Complex.I_sq]; ring
/-- Second Kramers–Wannier root-duality identity (equation (1419)). -/
theorem kramersWannier_star_regularOctahedronCoupling :
    kramersWannier (star regularOctahedronCoupling) = regularCubeCoupling := by
  rw [kramersWannier_star, kramersWannier_regularOctahedronCoupling, star_star]
/-- Third Kramers–Wannier root-duality identity (equation (1421)). -/
theorem kramersWannier_neg_regularOctahedronCoupling :
    kramersWannier (-regularOctahedronCoupling) = regularCubeCompanionRoot := by
  rw [kramersWannier_neg, kramersWannier_regularOctahedronCoupling,
    regularCubeCompanionRoot_eq_inv_star]
/-- Fourth Kramers–Wannier root-duality identity (equation (1423)). -/
theorem kramersWannier_neg_star_regularOctahedronCoupling :
    kramersWannier (-star regularOctahedronCoupling) = star regularCubeCompanionRoot := by
  rw [← star_neg, kramersWannier_star, kramersWannier_neg_regularOctahedronCoupling]

/-- Polynomial Kramers–Wannier duality from `cubeHomoLoopPoly` to `doublePyramidHomoLoopPoly`. -/
theorem cubeHomoLoopPoly_kramersWannier {Y : ℂ} (hY : 1 + Y ≠ 0) :
    cubeHomoLoopPoly (kramersWannier Y) =
      (32 / (1 + Y) ^ 12) * doublePyramidHomoLoopPoly Y := by
  rw [cubeHomoLoopPoly_def, doublePyramidHomoLoopPoly_def, kramersWannier_def]
  field_simp [hY]; ring
/-- Dual polynomial Kramers–Wannier identity (`doublePyramidHomoLoopPoly` to `cubeHomoLoopPoly`). -/
theorem doublePyramidHomoLoopPoly_kramersWannier {Y : ℂ} (hY : 1 + Y ≠ 0) :
    doublePyramidHomoLoopPoly (kramersWannier Y) =
      (128 / (1 + Y) ^ 12) * cubeHomoLoopPoly Y := by
  rw [doublePyramidHomoLoopPoly_def, cubeHomoLoopPoly_def, kramersWannier_def]
  field_simp [hY]
  ring

/-- Away from $\cosh(y_e) = 0$, couplings realizing `regularCubeCoupling` annihilate
`isingPartition doublePyramidGraph`. -/
theorem isingPartition_doublePyramidGraph_eq_zero_of_regularCubeCoupling
    {y : E(doublePyramidGraph) → ℂ} (hc : ∀ e, Complex.cosh (y e) ≠ 0)
    (hy : ∀ e, Complex.tanh (y e) = regularCubeCoupling) :
    isingPartition doublePyramidGraph y = 0 := by
  rw [isingPartition_eq_zero_iff_loopPolynomial_eq_zero doublePyramidGraph y hc, funext hy]
  exact loopPolynomial_doublePyramidGraph_regularCubeCoupling

/-- Non-vacuity witness: non-singular complex Ising couplings realizing `regularCubeCoupling` on
`doublePyramidGraph`. -/
theorem exists_isingPartition_doublePyramidGraph_regularCubeCoupling_eq_zero :
    ∃ y : E(doublePyramidGraph) → ℂ,
      (∀ e, Complex.cosh (y e) ≠ 0) ∧
      (∀ e, Complex.tanh (y e) = regularCubeCoupling) ∧
      isingPartition doublePyramidGraph y = 0 := by
  have him : regularCubeCoupling.im = (2 - Real.sqrt 2) / 2 := by
    rw [regularCubeCoupling_eq_half]
    simp [sub_div]
  have hlt2 : Real.sqrt 2 < 2 := by
    rw [← sqrt_four]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h1 : regularCubeCoupling ≠ 1 := fun hEq ↦ by
    rw [hEq, Complex.one_im] at him
    linarith
  have hm1 : regularCubeCoupling ≠ -1 := fun hEq ↦ by
    rw [hEq, Complex.neg_im, Complex.one_im, neg_zero] at him
    linarith
  obtain ⟨y₀, hy₀_cosh, hy₀_tanh⟩ := exists_cosh_ne_zero_and_tanh_eq h1 hm1
  exact ⟨fun _ ↦ y₀, fun _ ↦ hy₀_cosh, fun _ ↦ hy₀_tanh,
    isingPartition_doublePyramidGraph_eq_zero_of_regularCubeCoupling
      (fun _ ↦ hy₀_cosh) (fun _ ↦ hy₀_tanh)⟩

/-- Away from $\cosh(y_e) = 0$, couplings realizing `regularOctahedronCoupling` annihilate
`isingPartition cubeGraph`. -/
theorem isingPartition_cubeGraph_eq_zero_of_regularOctahedronCoupling
    {y : E(cubeGraph) → ℂ} (hc : ∀ e, Complex.cosh (y e) ≠ 0)
    (hy : ∀ e, Complex.tanh (y e) = regularOctahedronCoupling) :
    isingPartition cubeGraph y = 0 := by
  rw [isingPartition_eq_zero_iff_loopPolynomial_eq_zero cubeGraph y hc, funext hy]
  exact loopPolynomial_cubeGraph_regularOctahedronCoupling

/-- Non-vacuity witness: non-singular complex Ising couplings realizing `regularOctahedronCoupling`
on `cubeGraph`. -/
theorem exists_isingPartition_cubeGraph_regularOctahedronCoupling_eq_zero :
    ∃ y : E(cubeGraph) → ℂ,
      (∀ e, Complex.cosh (y e) ≠ 0) ∧
      (∀ e, Complex.tanh (y e) = regularOctahedronCoupling) ∧
      isingPartition cubeGraph y = 0 := by
  have him : regularOctahedronCoupling.im = 1 / 3 := by
    rw [regularOctahedronCoupling_def]
    simp
  have h1 : regularOctahedronCoupling ≠ 1 := fun hEq ↦ by
    rw [hEq, Complex.one_im] at him
    norm_num at him
  have hm1 : regularOctahedronCoupling ≠ -1 := fun hEq ↦ by
    rw [hEq, Complex.neg_im, Complex.one_im, neg_zero] at him
    norm_num at him
  obtain ⟨y₀, hy₀_cosh, hy₀_tanh⟩ := exists_cosh_ne_zero_and_tanh_eq h1 hm1
  exact ⟨fun _ ↦ y₀, fun _ ↦ hy₀_cosh, fun _ ↦ hy₀_tanh,
    isingPartition_cubeGraph_eq_zero_of_regularOctahedronCoupling
      (fun _ ↦ hy₀_cosh) (fun _ ↦ hy₀_tanh)⟩

end Papers.arxiv_2409_11109
