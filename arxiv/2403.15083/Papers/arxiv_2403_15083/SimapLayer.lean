module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rocio Gonzalez-Diaz, Miguel A.
   Gutiérrez-Naranjo, Eduardo Paluzo-Hidalgo, "SIMAP: A simplicial-map layer for neural
   networks", arXiv:2403.15083 (v1), https://arxiv.org/abs/2403.15083v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Papers.arxiv_2403_15083.Basic
public import Papers.arxiv_2403_15083.SubdivisionMatrix

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Order.Chain

/-!
# SIMAP Layer, Subdivision Weight Transfer, and Worked XOR Classification

This module formalizes the SIMAP layer architecture, cross-entropy training gradient,
weight-transfer invariance across barycentric subdivisions, and the worked planar XOR
classification example from Subsection 3.3 of Rocio Gonzalez-Diaz,
Miguel A. Gutiérrez-Naranjo, and Eduardo Paluzo-Hidalgo, *"SIMAP: A simplicial-map layer for neural
networks"* (`arXiv:2403.15083v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_15083.SimapDomain`,
  `Papers.arxiv_2403_15083.subdivBarycentricCoords`: domain $|\sigma|$ and global barycentric
  coordinate vector $\xi_{\mathrm{Sd}^k \sigma}(x)$ across iterated barycentric subdivisions.
- `Papers.arxiv_2403_15083.subdivTransitionMatrix`,
  `Papers.arxiv_2403_15083.vecMul_subdivBarycentricCoords_subdivTransitionMatrix`: subdivision
  transition matrix $Q_k$ and coordinate invariance $\xi_{\mathrm{Sd}^{k+1}\sigma}(x) Q_k =
  \xi_{\mathrm{Sd}^k\sigma}(x)$.
- `Papers.arxiv_2403_15083.oneHotLabel`, `Papers.arxiv_2403_15083.softmax`,
  `Papers.arxiv_2403_15083.crossEntropyLoss`,
  `Papers.arxiv_2403_15083.hasDerivAt_crossEntropyLoss_softmax`: one-hot label vectors, softmax
  activation, cross-entropy loss, and its exact weight-entry derivative.
- `Papers.arxiv_2403_15083.coupledSimapLogits`, `Papers.arxiv_2403_15083.coupledSimapLayer`,
  `Papers.arxiv_2403_15083.coupledSimapLayer_transfer`: vertex-indexed SIMAP layer
  $\mathcal{N}^k(x)$ and weight-transfer invariance under $\Omega^{k+1} = Q_k \Omega^k$.
- `Papers.arxiv_2403_15083.StrictArgmaxClass`,
  `Papers.arxiv_2403_15083.strictArgmaxClass_softmax`: strict argmax classification predicate
  and its invariance under softmax.
- `Papers.arxiv_2403_15083.xorRawPoints`, `Papers.arxiv_2403_15083.xorLabels`,
  `Papers.arxiv_2403_15083.xorRescaledPoints`, `Papers.arxiv_2403_15083.xorDomainPoints`,
  `Papers.arxiv_2403_15083.xorBarycentricMatrix`,
  `Papers.arxiv_2403_15083.xorBarycentricMatrix_eq_enclosingBarycentricCoords`,
  `Papers.arxiv_2403_15083.xor_not_separable_depth_zero`,
  `Papers.arxiv_2403_15083.xor_separable_depth_one`: worked planar XOR classification example
  showing non-separability at depth $0$ and exact classification at depth $1$.

## Source correspondence

- `main.tex` (`arXiv:2403.15083v1`), Subsection
  `\label{subsec:training}` (lines 467–525, 632–696):
  - One-hot encoding, softmax, cross-entropy gradient, and SIMAP layer $\mathcal{N}^k$ (lines
    475–524): `oneHotLabel`, `softmax`, `crossEntropyLoss`,
    `hasDerivAt_crossEntropyLoss_softmax`, `coupledSimapLogits`, `coupledSimapLayer`,
    `subdivTransitionMatrix`, `vecMul_subdivBarycentricCoords_subdivTransitionMatrix`,
    `coupledSimapLayer_transfer`, `StrictArgmaxClass`.
  - Worked XOR example (`\label{example:XOR}`, lines 632–696): `xorRawPoints`, `xorLabels`,
    `xorRescaledPoints`, `xorDomainPoints`, `xorBarycentricMatrix`,
    `xorBarycentricMatrix_eq_enclosingBarycentricCoords`, `xor_not_separable_depth_zero`,
    `xor_separable_depth_one`.

## Formalization Notes

None in this module; see `Papers/arxiv_2403_15083/ClassificationCapacity.lean` and
`README.md#formalization-notes` for statement discrepancies and sharp repairs in the
VC-dimension and single-simplex multi-class capacity results of Subsection
`\label{subsec:training}`.
-/

@[expose] public section

namespace Papers.arxiv_2403_15083

open Finset Set

/-! ### 1. Domain and Global Subdivision Barycentric Coordinates -/

section SubdivisionCoordinates

/-- The closed enclosing $n$-simplex $|\sigma| \subseteq \mathbb{R}^n$ serving as the input domain
of SIMAP layers. -/
noncomputable abbrev SimapDomain (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  (enclosingSimplex n).closedSimplex

/-- Global barycentric coordinate $\xi_{\mathrm{Sd}^k \sigma}(x)_v$ of $x \in \mathbb{R}^n$ at
vertex $v$ of the $k$-th barycentric subdivision of `enclosingSimplex n`. -/
noncomputable def subdivBarycentricCoords (n k : ℕ) (x : EuclideanSpace ℝ (Fin n))
    (v : SubdivVertex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) k) : ℝ :=
  complexBarycentricCoord (subdivGeomComplex (enclosingSimplex n) k) x
    (subdivVertexEmbed (⊤ : AbstractSimplicialComplex (Fin (n + 1)))
      (enclosingSimplex n).points k v)

/-- Definitional unfolding of `subdivBarycentricCoords`. -/
theorem subdivBarycentricCoords_def (n k : ℕ) (x : EuclideanSpace ℝ (Fin n))
    (v : SubdivVertex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) k) :
    subdivBarycentricCoords n k x v =
      complexBarycentricCoord (subdivGeomComplex (enclosingSimplex n) k) x
        (subdivVertexEmbed (⊤ : AbstractSimplicialComplex (Fin (n + 1)))
          (enclosingSimplex n).points k v) :=
  rfl

/-- Global subdivision barycentric coordinates are always nonnegative. -/
theorem subdivBarycentricCoords_nonneg (n k : ℕ) (x : EuclideanSpace ℝ (Fin n))
    (v : SubdivVertex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) k) :
    0 ≤ subdivBarycentricCoords n k x v :=
  complexBarycentricCoord_nonneg (subdivGeomComplex (enclosingSimplex n) k) x _

private theorem sum_subdivBarycentricCoords_gen {M : Type*} [AddCommMonoid M] (n k : ℕ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ (enclosingSimplex n).closedSimplex)
    (f : EuclideanSpace ℝ (Fin n) → ℝ → M) (hf0 : ∀ w, f w 0 = 0) :
    ∃ ρ ∈ iterSubdivComplex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) k,
      x ∈ convexHull ℝ
        ((ρ.image (subdivVertexEmbed (⊤ : AbstractSimplicialComplex (Fin (n + 1)))
          (enclosingSimplex n).points k) : Finset _) : Set _) ∧
      ∑ v : SubdivVertex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) k,
        f (subdivVertexEmbed (⊤ : AbstractSimplicialComplex (Fin (n + 1)))
          (enclosingSimplex n).points k v) (subdivBarycentricCoords n k x v) =
        ∑ w ∈ ρ.image (subdivVertexEmbed (⊤ : AbstractSimplicialComplex (Fin (n + 1)))
          (enclosingSimplex n).points k),
          f w (complexBarycentricCoord (subdivGeomComplex (enclosingSimplex n) k) x w) := by
  classical
  let Gk := subdivGeomComplex (enclosingSimplex n) k
  let emb := subdivVertexEmbed (⊤ : AbstractSimplicialComplex (Fin (n + 1)))
    (enclosingSimplex n).points k
  have hx_space : x ∈ Gk.space := (subdivGeomComplex_space (enclosingSimplex n) k).symm ▸ hx
  obtain ⟨τ, hτ, hxτ⟩ := Gk.mem_space_iff.mp hx_space
  obtain ⟨ρ, hρ, rfl⟩ := (subdivGeomComplex_faces (enclosingSimplex n) k τ).mp hτ
  have hinj : Function.Injective emb := subdivVertexEmbed_top_injective (enclosingSimplex n) k
  refine ⟨ρ, hρ, hxτ, ?_⟩
  rw [← Finset.sum_subset (Finset.subset_univ ρ)]
  · rw [Finset.sum_image hinj.injOn]
    rfl
  · intro v _ hv
    have hv_not : emb v ∉ ρ.image emb := fun hmem ↦ by
      obtain ⟨u, hu, huv⟩ := Finset.mem_image.mp hmem
      exact hv (hinj huv ▸ hu)
    rw [subdivBarycentricCoords_def,
      complexBarycentricCoord_eq_zero_of_notMem_face Gk hτ hxτ hv_not, hf0]

/-- For every point $x$ in the closed enclosing simplex, its global subdivision barycentric
coordinates sum to $1$. -/
theorem sum_subdivBarycentricCoords (n k : ℕ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ (enclosingSimplex n).closedSimplex) :
    ∑ v : SubdivVertex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) k,
      subdivBarycentricCoords n k x v = 1 := by
  obtain ⟨ρ, hρ, hxρ, hsum⟩ :=
    sum_subdivBarycentricCoords_gen n k hx (fun _ r ↦ r) (fun _ ↦ rfl)
  have hface := (subdivGeomComplex_faces (enclosingSimplex n) k _).mpr ⟨ρ, hρ, rfl⟩
  exact hsum.trans (sum_complexBarycentricCoord_face _ hface hxρ)

/-- For every point $x$ in the closed enclosing simplex, the convex combination of the subdivision
vertices weighted by `subdivBarycentricCoords n k x` recovers $x$. -/
theorem sum_subdivBarycentricCoords_smul (n k : ℕ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ (enclosingSimplex n).closedSimplex) :
    ∑ v : SubdivVertex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) k,
      subdivBarycentricCoords n k x v •
        subdivVertexEmbed (⊤ : AbstractSimplicialComplex (Fin (n + 1)))
          (enclosingSimplex n).points k v = x := by
  obtain ⟨ρ, hρ, hxρ, hsum⟩ :=
    sum_subdivBarycentricCoords_gen n k hx (fun w r ↦ r • w) (fun _ ↦ zero_smul _ _)
  have hface := (subdivGeomComplex_faces (enclosingSimplex n) k _).mpr ⟨ρ, hρ, rfl⟩
  exact hsum.trans (sum_complexBarycentricCoord_face_smul _ hface hxρ)

/-- Evaluating `subdivBarycentricCoords` at a subdivision vertex yields the Kronecker indicator
at that vertex. -/
theorem subdivBarycentricCoords_vertex (n k : ℕ)
    (v w : SubdivVertex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) k) :
    subdivBarycentricCoords n k
      (subdivVertexEmbed (⊤ : AbstractSimplicialComplex (Fin (n + 1)))
        (enclosingSimplex n).points k v) w = if w = v then 1 else 0 := by
  classical
  have hv_mem : subdivVertexEmbed (⊤ : AbstractSimplicialComplex (Fin (n + 1)))
      (enclosingSimplex n).points k v ∈ (subdivGeomComplex (enclosingSimplex n) k).vertices :=
    (subdivGeomComplex_vertices (enclosingSimplex n) k).symm ▸ Set.mem_range_self v
  rw [subdivBarycentricCoords_def,
    complexBarycentricCoord_vertex (subdivGeomComplex (enclosingSimplex n) k) hv_mem _]
  have hinj : subdivVertexEmbed (⊤ : AbstractSimplicialComplex (Fin (n + 1)))
      (enclosingSimplex n).points k w =
    subdivVertexEmbed (⊤ : AbstractSimplicialComplex (Fin (n + 1)))
      (enclosingSimplex n).points k v ↔ w = v :=
    (subdivVertexEmbed_top_injective (enclosingSimplex n) k).eq_iff
  by_cases hwv : w = v
  · subst hwv; simp
  · have hne : subdivVertexEmbed (⊤ : AbstractSimplicialComplex (Fin (n + 1)))
        (enclosingSimplex n).points k w ≠
      subdivVertexEmbed (⊤ : AbstractSimplicialComplex (Fin (n + 1)))
        (enclosingSimplex n).points k v := fun h ↦ hwv (hinj.mp h)
    simp [hwv, hne]

/-- If $x$ lies in the convex hull of a face $\rho$ of $\mathrm{Sd}^k \sigma$, then
`subdivBarycentricCoords n k x v` vanishes for every vertex $v \notin \rho$. -/
theorem subdivBarycentricCoords_eq_zero_of_notMem_face (n k : ℕ)
    {ρ : Finset (SubdivVertex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) k)}
    (hρ : ρ ∈ iterSubdivComplex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) k)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ convexHull ℝ
      ((ρ.image (subdivVertexEmbed (⊤ : AbstractSimplicialComplex (Fin (n + 1)))
        (enclosingSimplex n).points k) : Finset _) : Set _))
    {v : SubdivVertex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) k} (hv : v ∉ ρ) :
    subdivBarycentricCoords n k x v = 0 := by
  classical
  let emb := subdivVertexEmbed (⊤ : AbstractSimplicialComplex (Fin (n + 1)))
    (enclosingSimplex n).points k
  have hface := (subdivGeomComplex_faces (enclosingSimplex n) k _).mpr ⟨ρ, hρ, rfl⟩
  have hv_not : emb v ∉ ρ.image emb := fun hmem ↦ by
    obtain ⟨u, hu, huv⟩ := Finset.mem_image.mp hmem
    exact hv ((subdivVertexEmbed_top_injective (enclosingSimplex n) k huv) ▸ hu)
  exact complexBarycentricCoord_eq_zero_of_notMem_face _ hface hx hv_not

/-- At subdivision depth $0$, `subdivBarycentricCoords n 0 x` coincides with
`enclosingBarycentricCoords n x` on the closed enclosing simplex. -/
theorem subdivBarycentricCoords_zero (n : ℕ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ (enclosingSimplex n).closedSimplex) :
    subdivBarycentricCoords n 0 x = enclosingBarycentricCoords n x := by
  have hsum0 : ∑ v : Fin (n + 1), subdivBarycentricCoords n 0 x v = 1 :=
    sum_subdivBarycentricCoords n 0 hx
  have hcomb0 : ∑ v : Fin (n + 1), subdivBarycentricCoords n 0 x v •
      (enclosingSimplex n).points v = x :=
    sum_subdivBarycentricCoords_smul n 0 hx
  exact (enclosingSimplex n).barycentric_coords_injective hsum0
    (sum_enclosingBarycentricCoords n x)
    (hcomb0.trans (sum_enclosingBarycentricCoords_smul n x).symm)

/-- Coordinate evaluation of `subdivBarycentricCoords` at subdivision depth $0$. -/
@[simp, grind =]
theorem subdivBarycentricCoords_zero_apply (n : ℕ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ (enclosingSimplex n).closedSimplex)
    (v : SubdivVertex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) 0) :
    subdivBarycentricCoords n 0 x v = enclosingBarycentricCoords n x v :=
  congrFun (subdivBarycentricCoords_zero n hx) v

end SubdivisionCoordinates

/-! ### 2. Subdivision Transition Matrix and Barycentric Invariance -/

section TransitionMatrix

/-- Global transition matrix $Q_k$ relating the barycentric coordinates of $\mathrm{Sd}^{k+1}\sigma$
to those of $\mathrm{Sd}^k \sigma$: entry $(\tau, u)$ equals $|\tau|^{-1}$ when $u \in \tau$ and
$0$ otherwise. -/
noncomputable def subdivTransitionMatrix (n k : ℕ) :
    Matrix (SubdivVertex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) (k + 1))
      (SubdivVertex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) k) ℝ :=
  Matrix.of fun τ u ↦ if u ∈ τ.1 then (τ.1.card : ℝ)⁻¹ else 0

/-- Definitional unfolding of `subdivTransitionMatrix`. -/
theorem subdivTransitionMatrix_def (n k : ℕ) :
    subdivTransitionMatrix n k =
      Matrix.of fun τ u ↦ if u ∈ τ.1 then (τ.1.card : ℝ)⁻¹ else 0 :=
  rfl

/-- Entry evaluation of `subdivTransitionMatrix`. -/
@[simp, grind =]
theorem subdivTransitionMatrix_apply (n k : ℕ)
    (τ : SubdivVertex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) (k + 1))
    (u : SubdivVertex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) k) :
    subdivTransitionMatrix n k τ u = if u ∈ τ.1 then (τ.1.card : ℝ)⁻¹ else 0 :=
  rfl

private theorem sum_subdivTransitionMatrix_row (n k : ℕ)
    (τ : SubdivVertex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) (k + 1)) :
    ∑ u : SubdivVertex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) k,
      subdivTransitionMatrix n k τ u = 1 := by
  classical
  have hne : τ.1.Nonempty := (iterSubdivComplex _ k).isRelLowerSet_faces.prop_of_mem τ.2
  have hpos : (τ.1.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
  simp only [subdivTransitionMatrix_apply, ← Finset.sum_filter]
  have hfilt : (Finset.univ.filter fun u ↦ u ∈ τ.1) = τ.1 := by ext u; simp
  rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos]

private theorem sum_subdivTransitionMatrix_smul (n k : ℕ)
    (τ : SubdivVertex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) (k + 1)) :
    ∑ u : SubdivVertex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) k,
      subdivTransitionMatrix n k τ u •
        subdivVertexEmbed (⊤ : AbstractSimplicialComplex (Fin (n + 1)))
          (enclosingSimplex n).points k u =
      subdivVertexEmbed (⊤ : AbstractSimplicialComplex (Fin (n + 1)))
        (enclosingSimplex n).points (k + 1) τ := by
  classical
  simp only [subdivTransitionMatrix_apply, ite_smul, zero_smul, ← Finset.sum_filter]
  have hfilt : (Finset.univ.filter fun u ↦ u ∈ τ.1) = τ.1 := by ext u; simp
  rw [hfilt, ← Finset.smul_sum, subdivVertexEmbed_succ_eq_smul_sum]

/-- Multiplying the depth-$(k + 1)$ global barycentric coordinate vector on the right by
`subdivTransitionMatrix n k` recovers the depth-$k$ global barycentric coordinate vector. -/
theorem vecMul_subdivBarycentricCoords_subdivTransitionMatrix (n k : ℕ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ (enclosingSimplex n).closedSimplex) :
    Matrix.vecMul (subdivBarycentricCoords n (k + 1) x) (subdivTransitionMatrix n k) =
      subdivBarycentricCoords n k x := by
  classical
  let TopSimp : AbstractSimplicialComplex (Fin (n + 1)) := ⊤
  let Kk := iterSubdivComplex TopSimp k
  let emb_k := subdivVertexEmbed TopSimp (enclosingSimplex n).points k
  let Gk := subdivGeomComplex (enclosingSimplex n) k
  let Gk1 := subdivGeomComplex (enclosingSimplex n) (k + 1)
  have hx1_space : x ∈ Gk1.space := (subdivGeomComplex_space (enclosingSimplex n) (k + 1)).symm ▸ hx
  obtain ⟨τ_geom, hτ_geom, hx_τ⟩ := Gk1.mem_space_iff.mp hx1_space
  obtain ⟨ρ, hρ, rfl⟩ := (subdivGeomComplex_faces (enclosingSimplex n) (k + 1) τ_geom).mp hτ_geom
  let ρ' : Finset (TauCeti.SetLike.Face Kk) := ρ
  have hρ_mem : ρ' ∈ TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      Kk.toPreAbstractSimplicialComplex := hρ
  have hρ_chain := TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp hρ_mem
  obtain ⟨σ, _, hσmax⟩ :=
    IsChain.exists_isGreatest hρ_chain.2 ρ'.finite_toSet hρ_chain.1
  let F := σ.1.image emb_k
  have hF : F ∈ Gk.faces := (subdivGeomComplex_faces (enclosingSimplex n) k F).mpr ⟨σ.1, σ.2, rfl⟩
  have hxF : x ∈ convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin n))) := by
    refine convexHull_min ?_ (convex_convexHull ℝ _) hx_τ
    rintro w hw
    obtain ⟨τ, hτρ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
    have hτ' : τ ∈ ρ' := hτρ
    have hτσ : τ.1 ⊆ σ.1 := TauCeti.SetLike.face_le_iff.mp (hσmax (Finset.mem_coe.mpr hτ'))
    have hτ_ne : τ.1.Nonempty := Kk.isRelLowerSet_faces.prop_of_mem τ.2
    have hτ_pos : (τ.1.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hτ_ne.card_pos.ne'
    change subdivVertexEmbed TopSimp (enclosingSimplex n).points (k + 1) τ ∈ _
    rw [subdivVertexEmbed_succ_eq_smul_sum, Finset.smul_sum]
    refine (convex_convexHull ℝ _).sum_mem (fun _ _ ↦ by positivity) ?_ fun u hu ↦
      subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem emb_k (hτσ hu)))
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hτ_pos]
  let a : SubdivVertex TopSimp k → ℝ :=
    Matrix.vecMul (subdivBarycentricCoords n (k + 1) x) (subdivTransitionMatrix n k)
  have ha_supp : ∀ u ∉ σ.1, a u = 0 := fun u hu ↦ by
    dsimp only [a]
    rw [Matrix.vecMul_apply_eq_sum]
    refine Finset.sum_eq_zero fun τ _ ↦ ?_
    by_cases hτρ : τ ∈ ρ
    · have hτ' : τ ∈ ρ' := hτρ
      have hτσ : τ.1 ⊆ σ.1 := TauCeti.SetLike.face_le_iff.mp (hσmax (Finset.mem_coe.mpr hτ'))
      have huτ : u ∉ τ.1 := fun h ↦ hu (hτσ h)
      simp [subdivTransitionMatrix_apply, huτ]
    · rw [subdivBarycentricCoords_eq_zero_of_notMem_face n (k + 1) hρ hx_τ hτρ, zero_mul]
  have ha_sum : ∑ u : SubdivVertex TopSimp k, a u = 1 := by
    dsimp only [a]
    simp_rw [Matrix.vecMul_apply_eq_sum]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun τ _ ↦ ?_).trans (sum_subdivBarycentricCoords n (k + 1) hx)
    rw [← Finset.mul_sum, sum_subdivTransitionMatrix_row n k τ, mul_one]
  have ha_comb : ∑ u : SubdivVertex TopSimp k, a u • emb_k u = x := by
    dsimp only [a]
    simp_rw [Matrix.vecMul_apply_eq_sum, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun τ _ ↦ ?_).trans
      (sum_subdivBarycentricCoords_smul n (k + 1) hx)
    simp_rw [mul_smul, ← Finset.smul_sum]
    rw [sum_subdivTransitionMatrix_smul n k τ]
  let b : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦
    ∑ u : SubdivVertex TopSimp k, if emb_k u = w then a u else 0
  have hinj_k : Function.Injective emb_k := subdivVertexEmbed_top_injective (enclosingSimplex n) k
  have hb_emb : ∀ u : SubdivVertex TopSimp k, b (emb_k u) = a u := fun u ↦ by
    dsimp only [b]
    rw [Finset.sum_eq_single u]
    · simp
    · intro u' _ hu'
      simp [hinj_k.ne hu']
    · intro hnot
      exact (hnot (Finset.mem_univ u)).elim
  have hb_supp : ∀ w ∉ F, b w = 0 := fun w hw ↦ by
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    split_ifs with heq
    · subst heq
      exact ha_supp u fun hu ↦ hw (Finset.mem_image_of_mem emb_k hu)
    · rfl
  have hb_sum : ∑ w ∈ F, b w = 1 := by
    rw [Finset.sum_image hinj_k.injOn]
    simp_rw [hb_emb]
    rw [Finset.sum_subset (Finset.subset_univ σ.1) (fun u _ hu ↦ ha_supp u hu)]
    exact ha_sum
  have hb_comb : ∑ w ∈ F, b w • w = x := by
    rw [Finset.sum_image hinj_k.injOn]
    simp_rw [hb_emb]
    rw [Finset.sum_subset (Finset.subset_univ σ.1)
      (fun u _ hu ↦ by rw [ha_supp u hu, zero_smul])]
    exact ha_comb
  have huniq := simplexBarycentricCoord_unique Gk hF hxF hb_supp hb_sum hb_comb
  have hcomplex := complexBarycentricCoord_eq_simplexBarycentricCoord Gk hF hxF
  ext u
  change a u = complexBarycentricCoord Gk x (emb_k u)
  rw [← hb_emb u, huniq, ← hcomplex]

end TransitionMatrix

/-! ### 3. One-Hot Encodings, Softmax, Cross-Entropy, and SIMAP Layer -/

section SimapLayerDefinition

/-- One-hot label vector $e_c \in \mathbb{R}^C$ for class $c \in \mathrm{Fin}\,C$. -/
def oneHotLabel {C : ℕ} (c : Fin C) : Fin C → ℝ :=
  Pi.single c 1

/-- Definitional unfolding of `oneHotLabel`. -/
theorem oneHotLabel_def {C : ℕ} (c : Fin C) :
    oneHotLabel c = Pi.single c 1 :=
  rfl

/-- Coordinate evaluation of `oneHotLabel`. -/
@[simp, grind =]
theorem oneHotLabel_apply {C : ℕ} (c j : Fin C) :
    oneHotLabel c j = if j = c then 1 else 0 := by
  simp [oneHotLabel, Pi.single_apply]

/-- Softmax probability distribution $\mathrm{softmax}(z)_j = e^{z_j} / \sum_r e^{z_r}$ on
$\mathbb{R}^C$. -/
noncomputable def softmax {C : ℕ} (z : Fin C → ℝ) (j : Fin C) : ℝ :=
  Real.exp (z j) / ∑ r : Fin C, Real.exp (z r)

/-- Definitional unfolding of `softmax`. -/
theorem softmax_def {C : ℕ} (z : Fin C → ℝ) (j : Fin C) :
    softmax z j = Real.exp (z j) / ∑ r : Fin C, Real.exp (z r) :=
  rfl

private theorem sum_exp_pos {C : ℕ} (z : Fin C → ℝ) (j : Fin C) :
    0 < ∑ r : Fin C, Real.exp (z r) :=
  Finset.sum_pos (fun r _ ↦ Real.exp_pos (z r)) ⟨j, Finset.mem_univ j⟩

/-- Every entry of `softmax z` is strictly positive. -/
theorem softmax_pos {C : ℕ} (z : Fin C → ℝ) (j : Fin C) :
    0 < softmax z j :=
  div_pos (Real.exp_pos (z j)) (sum_exp_pos z j)

/-- For $C > 0$, the entries of `softmax z` sum to $1$. -/
theorem sum_softmax {C : ℕ} (hC : 0 < C) (z : Fin C → ℝ) :
    ∑ j : Fin C, softmax z j = 1 := by
  have hpos : 0 < ∑ r : Fin C, Real.exp (z r) := sum_exp_pos z ⟨0, hC⟩
  simp only [softmax_def, ← Finset.sum_div]
  exact div_self hpos.ne'

/-- Softmax strictly preserves coordinate ordering: $\mathrm{softmax}(z)_a < \mathrm{softmax}(z)_b
\iff z_a < z_b$. -/
theorem softmax_lt_softmax_iff {C : ℕ} (z : Fin C → ℝ) (a b : Fin C) :
    softmax z a < softmax z b ↔ z a < z b := by
  simp only [softmax_def, div_lt_div_iff_of_pos_right (sum_exp_pos z a), Real.exp_lt_exp]

/-- Multi-class cross-entropy loss $\mathcal{L}(\ell, p) = -\sum_{h} \ell_h \log(p_h)$. -/
noncomputable def crossEntropyLoss {C : ℕ} (ℓ p : Fin C → ℝ) : ℝ :=
  -∑ h : Fin C, ℓ h * Real.log (p h)

/-- Definitional unfolding of `crossEntropyLoss`. -/
theorem crossEntropyLoss_def {C : ℕ} (ℓ p : Fin C → ℝ) :
    crossEntropyLoss ℓ p = -∑ h : Fin C, ℓ h * Real.log (p h) :=
  rfl

/-- Exact derivative of the cross-entropy loss of a softmax linear model with respect to entry
$(t, j)$ of the weight matrix $\Omega$ at perturbation $s = 0$:
$\left.\frac{d}{ds}\right|_{s=0} \mathcal{L}(e_c, \mathrm{softmax}(b (\Omega + s E_{t,j})))
= (\mathrm{softmax}(b \Omega)_j - (e_c)_j) b_t$. -/
theorem hasDerivAt_crossEntropyLoss_softmax {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : ℕ} (c j : Fin C) (b : ι → ℝ) (Ω : Matrix ι (Fin C) ℝ) (t : ι) :
    HasDerivAt
      (fun s : ℝ ↦ crossEntropyLoss (oneHotLabel c)
        (softmax (Matrix.vecMul b (Ω + s • Matrix.single t j 1))))
      ((softmax (Matrix.vecMul b Ω) j - oneHotLabel c j) * b t) 0 := by
  classical
  let z₀ : Fin C → ℝ := Matrix.vecMul b Ω
  let z : ℝ → Fin C → ℝ := fun s ↦ Matrix.vecMul b (Ω + s • Matrix.single t j 1)
  have hz_apply : ∀ (s : ℝ) (r : Fin C), z s r = z₀ r + if r = j then s * b t else 0 := by
    intro s r
    simp only [z, z₀, Matrix.vecMul_apply_eq_sum, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, mul_add, Finset.sum_add_distrib]
    refine congrArg (_ + ·) ?_
    by_cases hrj : r = j
    · subst hrj
      rw [Finset.sum_eq_single t]
      · simp only [Matrix.single_apply, and_self, ↓reduceIte, mul_one]
        ring
      · intro i _ hit
        rw [Matrix.single_apply, ite_eq_right (fun h ↦ (hit h.1.symm).elim), mul_zero, mul_zero]
      · intro hnot
        exact (hnot (Finset.mem_univ t)).elim
    · simp only [hrj, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Matrix.single_apply, ite_eq_right (fun h ↦ (hrj h.2.symm).elim), mul_zero, mul_zero]
  let A : ℝ := ∑ r ∈ Finset.univ.erase j, Real.exp (z₀ r)
  let g : ℝ → ℝ := fun s ↦ Real.exp (z₀ j + s * b t) + A
  have hg_eq : ∀ s : ℝ, ∑ r : Fin C, Real.exp (z s r) = g s := fun s ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    refine congrArg₂ (· + ·) (by simp [hz_apply s j]) (Finset.sum_congr rfl fun r hr ↦ ?_)
    have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
    simp [hz_apply s r, hrj]
  have hg0 : g 0 = ∑ r : Fin C, Real.exp (z₀ r) := by
    have hz0 : z 0 = z₀ := funext fun r ↦ by simp [hz_apply 0 r]
    rw [← hg_eq 0, hz0]
  have hg0_pos : 0 < g 0 := hg0.symm ▸ sum_exp_pos z₀ j
  have hloss_eq : ∀ s : ℝ,
      crossEntropyLoss (oneHotLabel c) (softmax (z s)) = Real.log (g s) - z s c := fun s ↦ by
    rw [crossEntropyLoss_def, Finset.sum_eq_single c]
    · simp only [oneHotLabel_apply, ↓reduceIte, one_mul, softmax_def, hg_eq s]
      rw [Real.log_div (Real.exp_pos _).ne' (hg_eq s ▸ sum_exp_pos (z s) c).ne', Real.log_exp]
      ring
    · intro h _ hhc
      simp [oneHotLabel_apply, hhc]
    · intro hnot
      exact (hnot (Finset.mem_univ c)).elim
  have hlin : HasDerivAt (fun s : ℝ ↦ z₀ j + s * b t) (b t) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (b t)).const_add (z₀ j)
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (z₀ j + s * b t)) (Real.exp (z₀ j) * b t) 0 := by
    simpa using hlin.exp
  have hg_deriv : HasDerivAt g (Real.exp (z₀ j) * b t) 0 := by
    simpa [g] using hexp.add_const A
  have hlog_deriv : HasDerivAt (fun s : ℝ ↦ Real.log (g s)) (softmax z₀ j * b t) 0 := by
    have h := hg_deriv.log hg0_pos.ne'
    have hcoeff : (Real.exp (z₀ j) * b t) / g 0 = softmax z₀ j * b t := by
      rw [hg0, softmax_def, div_mul_eq_mul_div]
    rwa [hcoeff] at h
  have hzc_deriv : HasDerivAt (fun s : ℝ ↦ z s c) (oneHotLabel c j * b t) 0 := by
    by_cases hcj : c = j
    · subst hcj
      have hfun : (fun s : ℝ ↦ z s c) = fun s : ℝ ↦ z₀ c + s * b t :=
        funext fun s ↦ by simp [hz_apply s c]
      rw [hfun]
      simpa [oneHotLabel_apply] using hlin
    · have hfun : (fun s : ℝ ↦ z s c) = fun _ : ℝ ↦ z₀ c :=
        funext fun s ↦ by simp [hz_apply s c, hcj]
      rw [hfun]
      simpa [oneHotLabel_apply, Ne.symm hcj] using hasDerivAt_const (0 : ℝ) (z₀ c)
  have hdiff := hlog_deriv.sub hzc_deriv
  have hderiv_eq : softmax z₀ j * b t - oneHotLabel c j * b t =
      (softmax z₀ j - oneHotLabel c j) * b t := by ring
  rw [hderiv_eq] at hdiff
  exact hdiff.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext fun s ↦ hloss_eq s))

/-- Pre-softmax logits $\xi_{\mathrm{Sd}^k \sigma}(x) \cdot \Omega^k$ of the vertex-indexed
SIMAP layer at subdivision depth $k$. -/
noncomputable def coupledSimapLogits (n k C : ℕ)
    (Ω : Matrix (SubdivVertex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) k) (Fin C) ℝ)
    (x : SimapDomain n) : Fin C → ℝ :=
  Matrix.vecMul (subdivBarycentricCoords n k x.1) Ω

/-- Definitional unfolding of `coupledSimapLogits`. -/
theorem coupledSimapLogits_def (n k C : ℕ)
    (Ω : Matrix (SubdivVertex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) k) (Fin C) ℝ)
    (x : SimapDomain n) :
    coupledSimapLogits n k C Ω x = Matrix.vecMul (subdivBarycentricCoords n k x.1) Ω :=
  rfl

/-- Evaluation of `coupledSimapLogits` at class $c \in \mathrm{Fin}\,C$. -/
@[simp, grind =]
theorem coupledSimapLogits_apply (n k C : ℕ)
    (Ω : Matrix (SubdivVertex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) k) (Fin C) ℝ)
    (x : SimapDomain n) (c : Fin C) :
    coupledSimapLogits n k C Ω x c =
      ∑ v : SubdivVertex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) k,
        subdivBarycentricCoords n k x.1 v * Ω v c :=
  Matrix.vecMul_apply_eq_sum _ _ _

/-- Output probability vector $\mathcal{N}^k(x) = \mathrm{softmax}(\xi_{\mathrm{Sd}^k \sigma}(x)
\cdot \Omega^k)$ of the vertex-indexed SIMAP layer at subdivision depth $k$. -/
noncomputable def coupledSimapLayer (n k C : ℕ)
    (Ω : Matrix (SubdivVertex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) k) (Fin C) ℝ)
    (x : SimapDomain n) : Fin C → ℝ :=
  softmax (coupledSimapLogits n k C Ω x)

/-- Definitional unfolding of `coupledSimapLayer`. -/
theorem coupledSimapLayer_def (n k C : ℕ)
    (Ω : Matrix (SubdivVertex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) k) (Fin C) ℝ)
    (x : SimapDomain n) :
    coupledSimapLayer n k C Ω x = softmax (coupledSimapLogits n k C Ω x) :=
  rfl

/-- Weight-transfer invariance of the SIMAP layer across barycentric subdivisions: setting
$\Omega^{k+1} = Q_k \Omega^k$ preserves both pre-softmax logits and post-softmax outputs
identically on $|\sigma|$. -/
theorem coupledSimapLayer_transfer (n k C : ℕ)
    (Ω : Matrix (SubdivVertex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) k) (Fin C) ℝ)
    (x : SimapDomain n) :
    coupledSimapLogits n (k + 1) C (subdivTransitionMatrix n k * Ω) x =
        coupledSimapLogits n k C Ω x ∧
      coupledSimapLayer n (k + 1) C (subdivTransitionMatrix n k * Ω) x =
        coupledSimapLayer n k C Ω x := by
  have hlogits : coupledSimapLogits n (k + 1) C (subdivTransitionMatrix n k * Ω) x =
      coupledSimapLogits n k C Ω x := by
    rw [coupledSimapLogits_def, coupledSimapLogits_def, ← Matrix.vecMul_vecMul,
      vecMul_subdivBarycentricCoords_subdivTransitionMatrix n k x.2]
  exact ⟨hlogits, by rw [coupledSimapLayer_def, coupledSimapLayer_def, hlogits]⟩

/-- Strict argmax classification predicate: class $c \in \mathrm{Fin}\,C$ strictly dominates all
other classes $c' \ne c$ in score vector $p$. -/
def StrictArgmaxClass {C : ℕ} (p : Fin C → ℝ) (c : Fin C) : Prop :=
  ∀ c' : Fin C, c' ≠ c → p c' < p c

/-- Definitional unfolding of `StrictArgmaxClass`. -/
theorem strictArgmaxClass_def {C : ℕ} (p : Fin C → ℝ) (c : Fin C) :
    StrictArgmaxClass p c = (∀ c' : Fin C, c' ≠ c → p c' < p c) :=
  rfl

/-- Characterization of `StrictArgmaxClass`. -/
@[simp, grind =]
theorem strictArgmaxClass_iff {C : ℕ} (p : Fin C → ℝ) (c : Fin C) :
    StrictArgmaxClass p c ↔ ∀ c' : Fin C, c' ≠ c → p c' < p c :=
  Iff.rfl

/-- `StrictArgmaxClass` is invariant under `softmax`. -/
theorem strictArgmaxClass_softmax {C : ℕ} (z : Fin C → ℝ) (c : Fin C) :
    StrictArgmaxClass (softmax z) c ↔ StrictArgmaxClass z c :=
  forall₂_congr fun c' _ ↦ softmax_lt_softmax_iff z c' c

end SimapLayerDefinition

/-! ### 4. Worked Planar XOR Classification Example -/

section WorkedXorExample

/-- The eight raw planar XOR dataset points $v^0, \dots, v^7 \in \mathbb{R}^2$. -/
noncomputable def xorRawPoints : Fin 8 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 1]
  | 1 => WithLp.toLp 2 ![3 / 2, 3 / 2]
  | 2 => WithLp.toLp 2 ![5 / 2, 5 / 2]
  | 3 => WithLp.toLp 2 ![3, 3]
  | 4 => WithLp.toLp 2 ![1, 3]
  | 5 => WithLp.toLp 2 ![3 / 2, 5 / 2]
  | 6 => WithLp.toLp 2 ![5 / 2, 3 / 2]
  | 7 => WithLp.toLp 2 ![3, 1]

/-- Binary class labels for the planar XOR dataset: class $0$ for $i < 4$ and class $1$ for
$i \ge 4$. -/
def xorLabels : Fin 8 → Fin 2 :=
  fun i ↦ if i.val < 4 then 0 else 1

/-- Definitional unfolding of `xorLabels`. -/
theorem xorLabels_def (i : Fin 8) :
    xorLabels i = if i.val < 4 then 0 else 1 :=
  rfl

/-- Centered and rescaled planar XOR dataset points $\frac{1}{2}(v^i - (1, 1))$ inside the unit
square $[0, 1]^2$. -/
noncomputable def xorRescaledPoints (i : Fin 8) : EuclideanSpace ℝ (Fin 2) :=
  (1 / 2 : ℝ) • (xorRawPoints i - WithLp.toLp 2 ![1, 1])

/-- Definitional unfolding of `xorRescaledPoints`. -/
theorem xorRescaledPoints_def (i : Fin 8) :
    xorRescaledPoints i = (1 / 2 : ℝ) • (xorRawPoints i - WithLp.toLp 2 ![1, 1]) :=
  rfl

/-- Every rescaled XOR point lies in the two-dimensional unit hypercube $[0, 1]^2$. -/
theorem xorRescaledPoints_mem_unitHypercube (i : Fin 8) :
    xorRescaledPoints i ∈ unitHypercube 2 := by
  intro j
  rw [xorRescaledPoints_def, Set.mem_Icc]
  fin_cases i <;> fin_cases j <;>
    simp [xorRawPoints, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
    norm_num

/-- The eight rescaled XOR points packaged as elements of `SimapDomain 2`. -/
noncomputable def xorDomainPoints (i : Fin 8) : SimapDomain 2 :=
  ⟨xorRescaledPoints i, unitHypercube_subset_enclosingSimplex 2
    (xorRescaledPoints_mem_unitHypercube i)⟩

/-- Coordinate evaluation of `xorDomainPoints`. -/
@[simp, grind =]
theorem xorDomainPoints_val (i : Fin 8) :
    (xorDomainPoints i).1 = xorRescaledPoints i :=
  rfl

/-- Explicit $8 \times 3$ matrix of barycentric coordinates of the rescaled XOR points with respect
to the enclosing $2$-simplex `enclosingSimplex 2`. -/
noncomputable def xorBarycentricMatrix : Matrix (Fin 8) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0
    | 1, 0 => 3 / 4 | 1, 1 => 1 / 8 | 1, 2 => 1 / 8
    | 2, 0 => 1 / 4 | 2, 1 => 3 / 8 | 2, 2 => 3 / 8
    | 3, 0 => 0 | 3, 1 => 1 / 2 | 3, 2 => 1 / 2
    | 4, 0 => 1 / 2 | 4, 1 => 0 | 4, 2 => 1 / 2
    | 5, 0 => 1 / 2 | 5, 1 => 1 / 8 | 5, 2 => 3 / 8
    | 6, 0 => 1 / 2 | 6, 1 => 3 / 8 | 6, 2 => 1 / 8
    | 7, 0 => 1 / 2 | 7, 1 => 1 / 2 | 7, 2 => 0

/-- Definitional unfolding of `xorBarycentricMatrix`. -/
theorem xorBarycentricMatrix_def :
    xorBarycentricMatrix = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0
      | 1, 0 => 3 / 4 | 1, 1 => 1 / 8 | 1, 2 => 1 / 8
      | 2, 0 => 1 / 4 | 2, 1 => 3 / 8 | 2, 2 => 3 / 8
      | 3, 0 => 0 | 3, 1 => 1 / 2 | 3, 2 => 1 / 2
      | 4, 0 => 1 / 2 | 4, 1 => 0 | 4, 2 => 1 / 2
      | 5, 0 => 1 / 2 | 5, 1 => 1 / 8 | 5, 2 => 3 / 8
      | 6, 0 => 1 / 2 | 6, 1 => 3 / 8 | 6, 2 => 1 / 8
      | 7, 0 => 1 / 2 | 7, 1 => 1 / 2 | 7, 2 => 0 :=
  rfl

/-- Every entry of `xorBarycentricMatrix` matches `enclosingBarycentricCoords 2` on the
corresponding rescaled XOR point. -/
theorem xorBarycentricMatrix_eq_enclosingBarycentricCoords (i : Fin 8) (j : Fin 3) :
    xorBarycentricMatrix i j = enclosingBarycentricCoords 2 (xorRescaledPoints i) j := by
  refine Fin.cases ?_ (fun r ↦ ?_) j
  · fin_cases i
    all_goals
      rw [enclosingBarycentricCoords_apply_zero, Fin.sum_univ_two]
      simp [xorBarycentricMatrix, xorRescaledPoints, xorRawPoints,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    all_goals norm_num
  · fin_cases i <;> fin_cases r
    all_goals
      rw [enclosingBarycentricCoords_apply_succ]
      simp [xorBarycentricMatrix, xorRescaledPoints, xorRawPoints,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    all_goals norm_num

/-- At subdivision depth $0$, no weight matrix $\Omega$ separates the eight planar XOR points
with strict argmax classification. -/
theorem xor_not_separable_depth_zero :
    ¬ ∃ Ω : Matrix (SubdivVertex (⊤ : AbstractSimplicialComplex (Fin 3)) 0) (Fin 2) ℝ,
      ∀ i : Fin 8,
        StrictArgmaxClass (coupledSimapLayer 2 0 2 Ω (xorDomainPoints i)) (xorLabels i) := by
  rintro ⟨Ω, hΩ⟩
  let d : Fin 8 → ℝ := fun i ↦
    coupledSimapLogits 2 0 2 Ω (xorDomainPoints i) 1 -
      coupledSimapLogits 2 0 2 Ω (xorDomainPoints i) 0
  have hd_eq : ∀ i : Fin 8, d i =
      ∑ j : Fin 3, xorBarycentricMatrix i j * (Ω j 1 - Ω j 0) := fun i ↦ by
    dsimp only [d]
    rw [coupledSimapLogits_apply, coupledSimapLogits_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [subdivBarycentricCoords_zero_apply 2 (xorDomainPoints i).2 j,
      xorDomainPoints_val, ← xorBarycentricMatrix_eq_enclosingBarycentricCoords i j]
    ring
  have hd1 : d 1 < 0 := sub_neg.mpr ((strictArgmaxClass_softmax _ 0).mp (hΩ 1) 1 (by decide))
  have hd2 : d 2 < 0 := sub_neg.mpr ((strictArgmaxClass_softmax _ 0).mp (hΩ 2) 1 (by decide))
  have hd5 : 0 < d 5 := sub_pos.mpr ((strictArgmaxClass_softmax _ 1).mp (hΩ 5) 0 (by decide))
  have hd6 : 0 < d 6 := sub_pos.mpr ((strictArgmaxClass_softmax _ 1).mp (hΩ 6) 0 (by decide))
  have hmid : d 1 + d 2 = d 5 + d 6 := by
    rw [hd_eq 1, hd_eq 2, hd_eq 5, hd_eq 6, Fin.sum_univ_three, Fin.sum_univ_three,
      Fin.sum_univ_three, Fin.sum_univ_three]
    simp [xorBarycentricMatrix]
    ring
  linarith

private abbrev Top3 : AbstractSimplicialComplex (Fin 3) := ⊤

private def mkTop3Face (s : Finset (Fin 3)) (hs : s.Nonempty) : SubdivVertex Top3 1 :=
  (⟨s, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr hs⟩ : TauCeti.SetLike.Face Top3)

private def xorV0 : SubdivVertex Top3 1 := mkTop3Face {0} (Finset.singleton_nonempty 0)
private def xorV1 : SubdivVertex Top3 1 := mkTop3Face {1} (Finset.singleton_nonempty 1)
private def xorV2 : SubdivVertex Top3 1 := mkTop3Face {2} (Finset.singleton_nonempty 2)
private def xorV01 : SubdivVertex Top3 1 := mkTop3Face {0, 1} (by decide)
private def xorV02 : SubdivVertex Top3 1 := mkTop3Face {0, 2} (by decide)
private def xorV12 : SubdivVertex Top3 1 := mkTop3Face {1, 2} (by decide)
private def xorV012 : SubdivVertex Top3 1 := mkTop3Face Finset.univ Finset.univ_nonempty

private theorem xorV_embed_pair (a b : Fin 3) (hab : a ≠ b) :
    subdivVertexEmbed Top3 (enclosingSimplex 2).points 1
      (mkTop3Face {a, b} (Finset.insert_nonempty a {b})) =
      (2 : ℝ)⁻¹ • ((enclosingSimplex 2).points a + (enclosingSimplex 2).points b) := by
  rw [subdivVertexEmbed_succ_eq_smul_sum]
  change (({a, b} : Finset (Fin 3)).card : ℝ)⁻¹ •
    ∑ σ ∈ ({a, b} : Finset (Fin 3)), (enclosingSimplex 2).points σ = _
  rw [Finset.sum_pair hab, Finset.card_pair hab]
  norm_num

private theorem xorV0_embed :
    subdivVertexEmbed Top3 (enclosingSimplex 2).points 1 xorV0 = WithLp.toLp 2 ![0, 0] := by
  refine (subdivVertexEmbed_succ_singleton Top3 (enclosingSimplex 2).points 0 (0 : Fin 3)).trans ?_
  ext j; fin_cases j <;> simp

private theorem xorV1_embed :
    subdivVertexEmbed Top3 (enclosingSimplex 2).points 1 xorV1 = WithLp.toLp 2 ![2, 0] := by
  refine (subdivVertexEmbed_succ_singleton Top3 (enclosingSimplex 2).points 0 (1 : Fin 3)).trans ?_
  change (enclosingSimplex 2).points (0 : Fin 2).succ = _
  simp only [enclosingSimplex_points_succ]
  ext j; fin_cases j <;> simp

private theorem xorV2_embed :
    subdivVertexEmbed Top3 (enclosingSimplex 2).points 1 xorV2 = WithLp.toLp 2 ![0, 2] := by
  refine (subdivVertexEmbed_succ_singleton Top3 (enclosingSimplex 2).points 0 (2 : Fin 3)).trans ?_
  change (enclosingSimplex 2).points (1 : Fin 2).succ = _
  simp only [enclosingSimplex_points_succ]
  ext j; fin_cases j <;> simp

private theorem xorV01_embed :
    subdivVertexEmbed Top3 (enclosingSimplex 2).points 1 xorV01 = WithLp.toLp 2 ![1, 0] := by
  rw [xorV01, xorV_embed_pair 0 1 (by decide)]
  change (2 : ℝ)⁻¹ • ((enclosingSimplex 2).points 0 +
    (enclosingSimplex 2).points (0 : Fin 2).succ) = _
  simp only [enclosingSimplex_points_zero, enclosingSimplex_points_succ, zero_add]
  ext j; fin_cases j <;> simp

private theorem xorV02_embed :
    subdivVertexEmbed Top3 (enclosingSimplex 2).points 1 xorV02 = WithLp.toLp 2 ![0, 1] := by
  rw [xorV02, xorV_embed_pair 0 2 (by decide)]
  change (2 : ℝ)⁻¹ • ((enclosingSimplex 2).points 0 +
    (enclosingSimplex 2).points (1 : Fin 2).succ) = _
  simp only [enclosingSimplex_points_zero, enclosingSimplex_points_succ, zero_add]
  ext j; fin_cases j <;> simp

private theorem xorV12_embed :
    subdivVertexEmbed Top3 (enclosingSimplex 2).points 1 xorV12 = WithLp.toLp 2 ![1, 1] := by
  rw [xorV12, xorV_embed_pair 1 2 (by decide)]
  change (2 : ℝ)⁻¹ • ((enclosingSimplex 2).points (0 : Fin 2).succ +
    (enclosingSimplex 2).points (1 : Fin 2).succ) = _
  simp only [enclosingSimplex_points_succ]
  ext j; fin_cases j <;> simp

private theorem xorV012_embed :
    subdivVertexEmbed Top3 (enclosingSimplex 2).points 1 xorV012 =
      WithLp.toLp 2 ![2 / 3, 2 / 3] := by
  rw [xorV012, subdivVertexEmbed_succ_eq_smul_sum]
  change ((Finset.univ : Finset (Fin 3)).card : ℝ)⁻¹ •
    ∑ σ : Fin 3, (enclosingSimplex 2).points σ = _
  rw [Fin.sum_univ_three]
  have hcard : ((Finset.univ : Finset (Fin 3)).card : ℝ) = 3 := by norm_num
  rw [hcard]
  change (3 : ℝ)⁻¹ • ((enclosingSimplex 2).points 0 +
    (enclosingSimplex 2).points (0 : Fin 2).succ +
    (enclosingSimplex 2).points (1 : Fin 2).succ) = _
  simp only [enclosingSimplex_points_zero, enclosingSimplex_points_succ, zero_add]
  ext j; fin_cases j <;> simp <;> norm_num

private theorem subdivBarycentricCoords_eq_of_triple
    {v₀ v₁ v₂ : SubdivVertex Top3 1} (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h12 : v₁ ≠ v₂)
    (hρ : ({v₀, v₁, v₂} : Finset (SubdivVertex Top3 1)) ∈ iterSubdivComplex Top3 1)
    {x : EuclideanSpace ℝ (Fin 2)} {a₀ a₁ a₂ : ℝ}
    (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hsum : a₀ + a₁ + a₂ = 1)
    (hcomb : a₀ • subdivVertexEmbed Top3 (enclosingSimplex 2).points 1 v₀ +
      a₁ • subdivVertexEmbed Top3 (enclosingSimplex 2).points 1 v₁ +
      a₂ • subdivVertexEmbed Top3 (enclosingSimplex 2).points 1 v₂ = x)
    (w : SubdivVertex Top3 1 → ℝ) :
    ∑ v : SubdivVertex Top3 1, subdivBarycentricCoords 2 1 x v * w v =
      a₀ * w v₀ + a₁ * w v₁ + a₂ * w v₂ := by
  classical
  let emb := subdivVertexEmbed Top3 (enclosingSimplex 2).points 1
  let G1 := subdivGeomComplex (enclosingSimplex 2) 1
  let ρ : Finset (SubdivVertex Top3 1) := {v₀, v₁, v₂}
  let F := ρ.image emb
  have hF : F ∈ G1.faces := (subdivGeomComplex_faces (enclosingSimplex 2) 1 F).mpr ⟨ρ, hρ, rfl⟩
  have hinj : Function.Injective emb := subdivVertexEmbed_top_injective (enclosingSimplex 2) 1
  have he01 : emb v₀ ≠ emb v₁ := hinj.ne h01
  have he02 : emb v₀ ≠ emb v₂ := hinj.ne h02
  have he12 : emb v₁ ≠ emb v₂ := hinj.ne h12
  have hF_eq : F = {emb v₀, emb v₁, emb v₂} := by
    simp only [F, ρ, Finset.image_insert, Finset.image_singleton]
  let c : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦
    if u = emb v₀ then a₀ else if u = emb v₁ then a₁ else if u = emb v₂ then a₂ else 0
  have hc0 : c (emb v₀) = a₀ := by simp [c]
  have hc1 : c (emb v₁) = a₁ := by simp [c, he01.symm]
  have hc2 : c (emb v₂) = a₂ := by simp [c, he02.symm, he12.symm]
  have hc_nonneg : ∀ u ∈ F, 0 ≤ c u := fun u hu ↦ by
    rw [hF_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · rwa [hc0]
    · rwa [hc1]
    · rwa [hc2]
  have hc_supp : ∀ u ∉ F, c u = 0 := fun u hu ↦ by
    rw [hF_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hu
    push Not at hu
    simp [c, hu.1, hu.2.1, hu.2.2]
  have hc_sum : ∑ u ∈ F, c u = 1 := by
    rw [hF_eq, Finset.sum_insert (by simp [he01, he02]),
      Finset.sum_insert (by simp [he12]), Finset.sum_singleton, ← add_assoc, hc0, hc1, hc2]
    exact hsum
  have hc_comb : ∑ u ∈ F, c u • u = x := by
    rw [hF_eq, Finset.sum_insert (by simp [he01, he02]),
      Finset.sum_insert (by simp [he12]), Finset.sum_singleton, ← add_assoc, hc0, hc1, hc2]
    exact hcomb
  have hxF : x ∈ convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [← hc_comb]
    exact (convex_convexHull ℝ _).sum_mem hc_nonneg hc_sum
      fun u hu ↦ subset_convexHull ℝ _ (Finset.mem_coe.mpr hu)
  have huniq := simplexBarycentricCoord_unique G1 hF hxF hc_supp hc_sum hc_comb
  have hcomplex := complexBarycentricCoord_eq_simplexBarycentricCoord G1 hF hxF
  have hcoord : ∀ v : SubdivVertex Top3 1, subdivBarycentricCoords 2 1 x v =
      (if v = v₀ then a₀ else 0) + (if v = v₁ then a₁ else 0) + (if v = v₂ then a₂ else 0) := by
    intro v
    change complexBarycentricCoord G1 x (emb v) = _
    rw [hcomplex, ← huniq]
    by_cases hv0 : v = v₀
    · subst hv0; simp [hc0, h01, h02]
    · by_cases hv1 : v = v₁
      · subst hv1; simp [hc1, hv0, h12]
      · by_cases hv2 : v = v₂
        · subst hv2; simp [hc2, hv0, hv1]
        · have hne0 : emb v ≠ emb v₀ := hinj.ne hv0
          have hne1 : emb v ≠ emb v₁ := hinj.ne hv1
          have hne2 : emb v ≠ emb v₂ := hinj.ne hv2
          simp [c, hv0, hv1, hv2, hne0, hne1, hne2]
  simp_rw [hcoord, add_mul, Finset.sum_add_distrib]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private def xorFaceSet (v : SubdivVertex Top3 1) : Finset (Fin 3) := v.1

private theorem triple_mem_iterSubdiv_one {a b c : SubdivVertex Top3 1}
    (hab : xorFaceSet a ⊆ xorFaceSet b) (hbc : xorFaceSet b ⊆ xorFaceSet c) :
    ({a, b, c} : Finset (SubdivVertex Top3 1)) ∈ iterSubdivComplex Top3 1 := by
  refine TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'.mpr
    ⟨Finset.insert_nonempty _ _, fun σ hσ τ hτ ↦ ?_⟩
  have hcases : ∀ x ∈ ({a, b, c} : Finset (SubdivVertex Top3 1)), x = a ∨ x = b ∨ x = c :=
    fun x hx ↦ by simpa [Finset.mem_insert, Finset.mem_singleton] using hx
  rcases hcases σ hσ with rfl | rfl | rfl <;> rcases hcases τ hτ with rfl | rfl | rfl
  · exact Or.inl Finset.Subset.rfl
  · exact Or.inl hab
  · exact Or.inl (hab.trans hbc)
  · exact Or.inr hab
  · exact Or.inl Finset.Subset.rfl
  · exact Or.inl hbc
  · exact Or.inr (hab.trans hbc)
  · exact Or.inr hbc
  · exact Or.inl Finset.Subset.rfl

private theorem xorChainA_mem :
    ({xorV0, xorV01, xorV012} : Finset (SubdivVertex Top3 1)) ∈ iterSubdivComplex Top3 1 :=
  triple_mem_iterSubdiv_one (by decide) (by decide)

private theorem xorChainB_mem :
    ({xorV0, xorV02, xorV012} : Finset (SubdivVertex Top3 1)) ∈ iterSubdivComplex Top3 1 :=
  triple_mem_iterSubdiv_one (by decide) (by decide)

private theorem xorChainC_mem :
    ({xorV1, xorV12, xorV012} : Finset (SubdivVertex Top3 1)) ∈ iterSubdivComplex Top3 1 :=
  triple_mem_iterSubdiv_one (by decide) (by decide)

private def xorDepthOneCol1 (v : SubdivVertex Top3 1) : ℝ :=
  if xorFaceSet v = {0} ∨ xorFaceSet v = {1, 2} ∨ xorFaceSet v = Finset.univ then -2
  else if xorFaceSet v = {0, 1} ∨ xorFaceSet v = {0, 2} then 3
  else 0

private def xorDepthOneMatrix : Matrix (SubdivVertex Top3 1) (Fin 2) ℝ :=
  Matrix.of fun v c ↦ if c = 1 then xorDepthOneCol1 v else 0

private theorem xorDepthOneCol1_of_neg {v : SubdivVertex Top3 1}
    (h : xorFaceSet v = {0} ∨ xorFaceSet v = {1, 2} ∨ xorFaceSet v = Finset.univ) :
    xorDepthOneCol1 v = -2 := by
  rw [xorDepthOneCol1, ite_eq_left_iff]
  intro h'
  exact (h' h).elim

private theorem xorDepthOneCol1_of_pos {v : SubdivVertex Top3 1}
    (h1 : ¬ (xorFaceSet v = {0} ∨ xorFaceSet v = {1, 2} ∨ xorFaceSet v = Finset.univ))
    (h2 : xorFaceSet v = {0, 1} ∨ xorFaceSet v = {0, 2}) :
    xorDepthOneCol1 v = 3 := by
  rw [xorDepthOneCol1, ite_eq_right_iff.mpr (fun h' ↦ (h1 h').elim), ite_eq_left_iff]
  intro h'
  exact (h' h2).elim

private theorem xorDepthOneCol1_of_zero {v : SubdivVertex Top3 1}
    (h1 : ¬ (xorFaceSet v = {0} ∨ xorFaceSet v = {1, 2} ∨ xorFaceSet v = Finset.univ))
    (h2 : ¬ (xorFaceSet v = {0, 1} ∨ xorFaceSet v = {0, 2})) :
    xorDepthOneCol1 v = 0 := by
  rw [xorDepthOneCol1, ite_eq_right_iff.mpr (fun h' ↦ (h1 h').elim),
    ite_eq_right_iff.mpr (fun h' ↦ (h2 h').elim)]

private theorem xorDepthOneCol1_eval :
    xorDepthOneCol1 xorV0 = -2 ∧
      xorDepthOneCol1 xorV1 = 0 ∧
      xorDepthOneCol1 xorV01 = 3 ∧
      xorDepthOneCol1 xorV02 = 3 ∧
      xorDepthOneCol1 xorV12 = -2 ∧
      xorDepthOneCol1 xorV012 = -2 :=
  ⟨xorDepthOneCol1_of_neg (by decide),
   xorDepthOneCol1_of_zero (by decide) (by decide),
   xorDepthOneCol1_of_pos (by decide) (by decide),
   xorDepthOneCol1_of_pos (by decide) (by decide),
   xorDepthOneCol1_of_neg (by decide),
   xorDepthOneCol1_of_neg (by decide)⟩

private theorem xorDepthOne_diff_eq (i : Fin 8) :
    coupledSimapLogits 2 1 2 xorDepthOneMatrix (xorDomainPoints i) 1 -
      coupledSimapLogits 2 1 2 xorDepthOneMatrix (xorDomainPoints i) 0 =
      ∑ v : SubdivVertex Top3 1, subdivBarycentricCoords 2 1 (xorRescaledPoints i) v *
        xorDepthOneCol1 v := by
  rw [coupledSimapLogits_apply, coupledSimapLogits_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp [xorDepthOneMatrix]

private theorem xor_point_class_zero (i : Fin 8) (hi : xorLabels i = 0)
    {v₀ v₁ v₂ : SubdivVertex Top3 1} (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h12 : v₁ ≠ v₂)
    (hρ : ({v₀, v₁, v₂} : Finset (SubdivVertex Top3 1)) ∈ iterSubdivComplex Top3 1)
    {a₀ a₁ a₂ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hsum : a₀ + a₁ + a₂ = 1)
    (hcomb : a₀ • subdivVertexEmbed Top3 (enclosingSimplex 2).points 1 v₀ +
      a₁ • subdivVertexEmbed Top3 (enclosingSimplex 2).points 1 v₁ +
      a₂ • subdivVertexEmbed Top3 (enclosingSimplex 2).points 1 v₂ = xorRescaledPoints i)
    (hneg : a₀ * xorDepthOneCol1 v₀ + a₁ * xorDepthOneCol1 v₁ +
      a₂ * xorDepthOneCol1 v₂ < 0) :
    StrictArgmaxClass (coupledSimapLayer 2 1 2 xorDepthOneMatrix (xorDomainPoints i))
      (xorLabels i) := by
  rw [hi, coupledSimapLayer_def, strictArgmaxClass_softmax]
  intro c hc
  have hc1 : c = 1 := by fin_cases c <;> simp_all
  subst hc1
  have hdiff := xorDepthOne_diff_eq i
  rw [subdivBarycentricCoords_eq_of_triple h01 h02 h12 hρ ha₀ ha₁ ha₂ hsum hcomb
    xorDepthOneCol1] at hdiff
  linarith

private theorem xor_point_class_one (i : Fin 8) (hi : xorLabels i = 1)
    {v₀ v₁ v₂ : SubdivVertex Top3 1} (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h12 : v₁ ≠ v₂)
    (hρ : ({v₀, v₁, v₂} : Finset (SubdivVertex Top3 1)) ∈ iterSubdivComplex Top3 1)
    {a₀ a₁ a₂ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hsum : a₀ + a₁ + a₂ = 1)
    (hcomb : a₀ • subdivVertexEmbed Top3 (enclosingSimplex 2).points 1 v₀ +
      a₁ • subdivVertexEmbed Top3 (enclosingSimplex 2).points 1 v₁ +
      a₂ • subdivVertexEmbed Top3 (enclosingSimplex 2).points 1 v₂ = xorRescaledPoints i)
    (hpos : 0 < a₀ * xorDepthOneCol1 v₀ + a₁ * xorDepthOneCol1 v₁ +
      a₂ * xorDepthOneCol1 v₂) :
    StrictArgmaxClass (coupledSimapLayer 2 1 2 xorDepthOneMatrix (xorDomainPoints i))
      (xorLabels i) := by
  rw [hi, coupledSimapLayer_def, strictArgmaxClass_softmax]
  intro c hc
  have hc0 : c = 0 := by fin_cases c <;> simp_all
  subst hc0
  have hdiff := xorDepthOne_diff_eq i
  rw [subdivBarycentricCoords_eq_of_triple h01 h02 h12 hρ ha₀ ha₁ ha₂ hsum hcomb
    xorDepthOneCol1] at hdiff
  linarith

/-- At subdivision depth $1$, there exists an explicit $7 \times 2$ weight matrix $\Omega^1$
for which the SIMAP layer $\mathcal{N}^1$ strictly classifies all eight planar XOR points. -/
theorem xor_separable_depth_one :
    ∃ Ω : Matrix (SubdivVertex (⊤ : AbstractSimplicialComplex (Fin 3)) 1) (Fin 2) ℝ,
      ∀ i : Fin 8,
        StrictArgmaxClass (coupledSimapLayer 2 1 2 Ω (xorDomainPoints i)) (xorLabels i) := by
  refine ⟨xorDepthOneMatrix, fun i ↦ ?_⟩
  obtain ⟨hv0, hv1, hv01, hv02, hv12, hv012⟩ := xorDepthOneCol1_eval
  fin_cases i
  · exact xor_point_class_zero 0 (by decide) (by decide) (by decide) (by decide) xorChainA_mem
      (a₀ := 1) (a₁ := 0) (a₂ := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [xorV0_embed, xorV01_embed, xorV012_embed]; ext j; fin_cases j <;>
        simp [xorRescaledPoints, xorRawPoints])
      (by rw [hv0, hv01, hv012]; norm_num)
  · exact xor_point_class_zero 1 (by decide) (by decide) (by decide) (by decide) xorChainA_mem
      (a₀ := 5 / 8) (a₁ := 0) (a₂ := 3 / 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [xorV0_embed, xorV01_embed, xorV012_embed]; ext j; fin_cases j <;>
        simp [xorRescaledPoints, xorRawPoints, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
        norm_num)
      (by rw [hv0, hv01, hv012]; norm_num)
  · exact xor_point_class_zero 2 (by decide) (by decide) (by decide) (by decide) xorChainC_mem
      (a₀ := 0) (a₁ := 1 / 4) (a₂ := 3 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [xorV1_embed, xorV12_embed, xorV012_embed]; ext j; fin_cases j <;>
        simp [xorRescaledPoints, xorRawPoints, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
        norm_num)
      (by rw [hv1, hv12, hv012]; norm_num)
  · exact xor_point_class_zero 3 (by decide) (by decide) (by decide) (by decide) xorChainC_mem
      (a₀ := 0) (a₁ := 1) (a₂ := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [xorV1_embed, xorV12_embed, xorV012_embed]; ext j; fin_cases j <;>
        simp [xorRescaledPoints, xorRawPoints, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
        norm_num)
      (by rw [hv1, hv12, hv012]; norm_num)
  · exact xor_point_class_one 4 (by decide) (by decide) (by decide) (by decide) xorChainB_mem
      (a₀ := 0) (a₁ := 1) (a₂ := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by
        rw [xorV0_embed, xorV02_embed, xorV012_embed]
        ext j
        fin_cases j <;>
          simp [xorRescaledPoints, xorRawPoints, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num)
      (by rw [hv0, hv02, hv012]; norm_num)
  · exact xor_point_class_one 5 (by decide) (by decide) (by decide) (by decide) xorChainB_mem
      (a₀ := 1 / 8) (a₁ := 1 / 2) (a₂ := 3 / 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [xorV0_embed, xorV02_embed, xorV012_embed]; ext j; fin_cases j <;>
        simp [xorRescaledPoints, xorRawPoints, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
        norm_num)
      (by rw [hv0, hv02, hv012]; norm_num)
  · exact xor_point_class_one 6 (by decide) (by decide) (by decide) (by decide) xorChainA_mem
      (a₀ := 1 / 8) (a₁ := 1 / 2) (a₂ := 3 / 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [xorV0_embed, xorV01_embed, xorV012_embed]; ext j; fin_cases j <;>
        simp [xorRescaledPoints, xorRawPoints, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
        norm_num)
      (by rw [hv0, hv01, hv012]; norm_num)
  · exact xor_point_class_one 7 (by decide) (by decide) (by decide) (by decide) xorChainA_mem
      (a₀ := 0) (a₁ := 1) (a₂ := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by
        rw [xorV0_embed, xorV01_embed, xorV012_embed]
        ext j
        fin_cases j <;>
          simp [xorRescaledPoints, xorRawPoints, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num)
      (by rw [hv0, hv01, hv012]; norm_num)

end WorkedXorExample

end Papers.arxiv_2403_15083
