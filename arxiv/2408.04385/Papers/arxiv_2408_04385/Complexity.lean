module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Dima, Simon Fischer, Jobst Heitzig,
   Joss Oliver, "Non-maximizing policies that fulfill multi-criterion aspirations in
   expectation", arXiv:2408.04385 (v2), https://arxiv.org/abs/2408.04385, DOI:
   https://doi.org/10.1007/978-3-031-73903-3_8. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2408_04385.ShrinkingPolicy

import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Computational Complexity of Shrinking Aspiration Propagation and Action Selection

Dual H/V-polytope representations, exact affine-basis H-representation of $d$-simplices,
homothety-translation H/V updates, exact linear-system and inequality-form LP reductions for
Proposition 1 (`MAIN.tex:388–407`) and Proposition 2 (`MAIN.tex:517–533`) of Dima,
Fischer, Heitzig, and Oliver (`arXiv:2408.04385v2`) under standard Lean axioms.

## Source correspondence

`MAIN.tex` (`arXiv:2408.04385v2`, Section 4):
- Proposition 1 (`MAIN.tex:388–407`): `HVPolytope`, `simplexToHVPolytope`,
  `HVPolytope.homothetyTranslate`, `tracingMatrix`, `chebyshevMatrix`, `stateShrinkMatrix`,
  `prop1TotalCost`, `prop1_complexity_isBigO`, `prop1_simplex_isBigO`.
- Proposition 2 (lines 517–533): `dirActionMatrix`, `actionShrinkDistLPMatrix`,
  `actionShiftLPMatrix`, `sum_smul_singleton_add_smul_eq`, `candidateMixtureMatrix`,
  `prop2TotalCost`, `prop2_complexity_isBigO`, `prop2_simplex_isBigO`.

## Formalization Notes

1. `MAIN.tex` line 384 constrains $r_{s'} \in [0, 1]$, adding one constraint row ($r \le 1$) to the
   $(d + 1) k_v$ polytope containment constraints in `stateShrinkMatrix` (`(d + 1) * k_v + 1`
   rows total); this preserves the Proposition 1 Big-O bounds.
2. `MAIN.tex` line 526 (proof of Proposition 2) writes $O(f(k_v, d) L)$ for computing
   $x = C(\mathcal{E})$, a minor typo for $O(f(k_c, d) L)$ from Proposition 1 (`MAIN.tex` line 397,
   matching `chebyshevMatrix`); Algorithm 2 iterates over $i = 0, \dots, d + 1$ ($d + 1$
   directional-action LP checks for $i > 0$ and $d + 2$ `ShrinkAspiration` steps). Neither alters
   `prop2_complexity_isBigO` or `prop2_simplex_isBigO`.
-/

public section

namespace Papers.arxiv_2408_04385

open LinearProgramming Set
open scoped Matrix Pointwise

/-! ### Dual H/V Polytopes, Simplex H-Representation, and Homothety Updates -/

section HVPolytope
/-- Dual H- and V-representation of a nonempty compact convex polytope in $\mathbb{R}^d$ with
$k_c$ halfspace constraints $A x \le b$ and $k_v > 0$ generating vertices. -/
structure HVPolytope (d k_c k_v : ℕ) where
  /-- Constraint matrix $A \in \mathbb{R}^{k_c \times d}$. -/
  A : Matrix (Fin k_c) (Fin d) ℝ
  /-- Right-hand side vector $b \in \mathbb{R}^{k_c}$. -/
  b : Fin k_c → ℝ
  /-- Generating vertices $V_1, \dots, V_{k_v} \in \mathbb{R}^d$. -/
  verts : Fin k_v → EuclideanSpace ℝ (Fin d)
  /-- Nonemptiness of the vertex index set (`0 < k_v`). -/
  verts_pos : 0 < k_v
  /-- Equivalence between the halfspace polyhedron and vertex convex hull. -/
  h_eq_v : WithLp.toLp 2 '' (A.halfspacePolyhedron b) = convexHull ℝ (Set.range verts)

/-- Halfspace set $\{x \in \mathbb{R}^d \mid A x \le b\}$ of an `HVPolytope`. -/
def HVPolytope.hSet {d k_c k_v : ℕ} (P : HVPolytope d k_c k_v) :
    Set (EuclideanSpace ℝ (Fin d)) := WithLp.toLp 2 '' (P.A.halfspacePolyhedron P.b)
theorem HVPolytope.hSet_def {d k_c k_v : ℕ} (P : HVPolytope d k_c k_v) :
    P.hSet = WithLp.toLp 2 '' (P.A.halfspacePolyhedron P.b) := by rfl

/-- Vertex convex hull $\mathrm{conv}\{V_k\}$ of an `HVPolytope`. -/
def HVPolytope.vSet {d k_c k_v : ℕ} (P : HVPolytope d k_c k_v) :
    Set (EuclideanSpace ℝ (Fin d)) := convexHull ℝ (Set.range P.verts)
theorem HVPolytope.vSet_def {d k_c k_v : ℕ} (P : HVPolytope d k_c k_v) :
    P.vSet = convexHull ℝ (Set.range P.verts) := by rfl
theorem HVPolytope.hSet_eq_vSet {d k_c k_v : ℕ} (P : HVPolytope d k_c k_v) :
    P.hSet = P.vSet := P.h_eq_v
@[simp] theorem HVPolytope.mem_hSet_iff {d k_c k_v : ℕ} {P : HVPolytope d k_c k_v}
    {x : EuclideanSpace ℝ (Fin d)} : x ∈ P.hSet ↔ P.A *ᵥ x.ofLp ≤ P.b :=
  HVPolytope.hSet_def P ▸
    ⟨fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using Matrix.mem_halfspacePolyhedron_iff.mp hy,
      fun hx ↦ ⟨x.ofLp, Matrix.mem_halfspacePolyhedron_iff.mpr hx, WithLp.toLp_ofLp 2 x⟩⟩
private lemma dotProduct_ofLp_eq_inner {d : ℕ} (u : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    u ⬝ᵥ x.ofLp = inner ℝ (WithLp.toLp 2 u) x := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.inner_apply, mul_comm]
theorem HVPolytope.mem_hSet_iff_inner {d k_c k_v : ℕ} {P : HVPolytope d k_c k_v}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ P.hSet ↔ ∀ i : Fin k_c, inner ℝ (WithLp.toLp 2 (P.A i)) x ≤ P.b i := by
  rw [HVPolytope.mem_hSet_iff, Pi.le_def]; exact forall_congr' fun i ↦ by
    change P.A i ⬝ᵥ x.ofLp ≤ P.b i ↔ _; rw [dotProduct_ofLp_eq_inner]
theorem HVPolytope.vSet_nonempty {d k_c k_v : ℕ} (P : HVPolytope d k_c k_v) : P.vSet.Nonempty :=
  ⟨P.verts ⟨0, P.verts_pos⟩, subset_convexHull ℝ _ (mem_range_self _)⟩
theorem HVPolytope.convex_vSet {d k_c k_v : ℕ} (P : HVPolytope d k_c k_v) : Convex ℝ P.vSet :=
  convex_convexHull ℝ (Set.range P.verts)
theorem HVPolytope.isCompact_vSet {d k_c k_v : ℕ} (P : HVPolytope d k_c k_v) :
    IsCompact P.vSet := (finite_range P.verts).isCompact_convexHull ℝ
theorem HVPolytope.isCompactPolyhedron_vSet {d k_c k_v : ℕ} (P : HVPolytope d k_c k_v) :
    Convex.IsCompactPolyhedron P.vSet :=
  Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr
    ⟨P.vSet_nonempty, Finset.univ.image P.verts,
      by rw [HVPolytope.vSet_def, Finset.coe_image, Finset.coe_univ, Set.image_univ]⟩
theorem HVPolytope.verts_mem_vSet {d k_c k_v : ℕ} (P : HVPolytope d k_c k_v) (k : Fin k_v) :
    P.verts k ∈ P.vSet := subset_convexHull ℝ _ (mem_range_self k)
theorem HVPolytope.verts_mem_hSet {d k_c k_v : ℕ} (P : HVPolytope d k_c k_v) (k : Fin k_v) :
    P.verts k ∈ P.hSet := P.hSet_eq_vSet ▸ P.verts_mem_vSet k

/-- Coordinatewise minimum over the vertices of `P`, providing a global lower bound on
`P.vSet`. -/
noncomputable def HVPolytope.coordLowerBound {d k_c k_v : ℕ} (P : HVPolytope d k_c k_v)
    (j : Fin d) : ℝ :=
  Finset.univ.inf' ⟨⟨0, P.verts_pos⟩, Finset.mem_univ _⟩ (fun k ↦ (P.verts k).ofLp j)
theorem HVPolytope.coordLowerBound_def {d k_c k_v : ℕ} (P : HVPolytope d k_c k_v) (j : Fin d) :
    P.coordLowerBound j = Finset.univ.inf' ⟨⟨0, P.verts_pos⟩, Finset.mem_univ _⟩
      (fun k ↦ (P.verts k).ofLp j) := by rfl
theorem HVPolytope.coordLowerBound_le_vert {d k_c k_v : ℕ} (P : HVPolytope d k_c k_v)
    (k : Fin k_v) (j : Fin d) : P.coordLowerBound j ≤ (P.verts k).ofLp j :=
  Finset.inf'_le (fun k ↦ (P.verts k).ofLp j) (Finset.mem_univ k)
theorem HVPolytope.coordLowerBound_le_of_mem_vSet {d k_c k_v : ℕ} (P : HVPolytope d k_c k_v)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ P.vSet) (j : Fin d) :
    P.coordLowerBound j ≤ z.ofLp j := by
  classical
  rw [HVPolytope.vSet_def, convexHull_range_eq_exists_affineCombination] at hz
  obtain ⟨t, w, hw_nn, hw_sum, rfl⟩ := hz
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  exact (le_of_eq (by rw [← Finset.sum_mul, hw_sum, one_mul])).trans (Finset.sum_le_sum
    fun k hk ↦ mul_le_mul_of_nonneg_left (P.coordLowerBound_le_vert k j) (hw_nn k hk))
private noncomputable def simplexAffineBasis {d : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    AffineBasis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin d)) :=
  ⟨s.points, s.independent, s.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
    (by simp [finrank_euclideanSpace])⟩
private lemma mem_closedSimplex_iff_coord_nonneg {d : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ s.closedSimplex ↔ ∀ i : Fin (d + 1), 0 ≤ (simplexAffineBasis s).coord i x := by
  let b := simplexAffineBasis s; rw [s.mem_closedSimplex_iff]
  refine ⟨fun ⟨α, hα0, hα1, hx⟩ i ↦ ?_, fun h ↦ ⟨fun i ↦ b.coord i x, h,
    b.sum_coord_apply_eq_one x, b.linear_combination_coord_eq_self x⟩⟩
  exact (congrFun (s.barycentric_coords_injective (b.sum_coord_apply_eq_one x) hα1
    ((b.linear_combination_coord_eq_self x).trans hx.symm)) i).symm ▸ hα0 i
private lemma euclideanSpace_eq_sum_single {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    x = ∑ j : Fin d, x.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
  apply WithLp.ofLp_injective 2; ext k
  simp [WithLp.ofLp_sum, WithLp.ofLp_smul, PiLp.ofLp_single, Pi.single_apply]
private lemma simplex_coord_mulVec {d : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (i : Fin (d + 1)) (y : Fin d → ℝ) : (Matrix.of (fun i j ↦ -((simplexAffineBasis s).coord
      i).linear (EuclideanSpace.single j (1 : ℝ))) *ᵥ y) i =
      (simplexAffineBasis s).coord i 0 - (simplexAffineBasis s).coord i (WithLp.toLp 2 y) := by
  let b := simplexAffineBasis s
  have hvsub := (b.coord i).linear_apply_vsub (WithLp.toLp 2 y) 0
  simp only [vsub_eq_sub, sub_zero] at hvsub
  rw [show (Matrix.of (fun i j ↦ -(b.coord i).linear (EuclideanSpace.single j (1 : ℝ))) *ᵥ y) i
      = -(b.coord i).linear (WithLp.toLp 2 y) by
    conv_rhs => rw [euclideanSpace_eq_sum_single (WithLp.toLp 2 y)]
    simp [Matrix.mulVec, dotProduct, mul_comm, Finset.sum_neg_distrib], hvsub]; ring

/-- Dual H/V polytope representation of a real $d$-simplex in $\mathbb{R}^d$ via its barycentric
coordinate functionals. -/
noncomputable def simplexToHVPolytope {d : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) : HVPolytope d (d + 1) (d + 1) where
  A := Matrix.of fun i j ↦
    -((simplexAffineBasis s).coord i).linear (EuclideanSpace.single j (1 : ℝ))
  b := fun i ↦ (simplexAffineBasis s).coord i 0; verts := s.points; verts_pos := Nat.succ_pos d
  h_eq_v := by
    rw [← s.closedSimplex_def]; ext x; rw [mem_closedSimplex_iff_coord_nonneg]
    refine ⟨fun ⟨y, hy, hyx⟩ i ↦ ?_, fun hx ↦ ⟨x.ofLp, fun i ↦ ?_, WithLp.toLp_ofLp 2 x⟩⟩
    · have hyi := Matrix.mem_halfspacePolyhedron_iff.mp hy i
      rw [simplex_coord_mulVec, hyx] at hyi; linarith
    · rw [simplex_coord_mulVec, WithLp.toLp_ofLp]; linarith [hx i]
@[simp] theorem simplexToHVPolytope_verts {d : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    (simplexToHVPolytope s).verts = s.points := by rfl
@[simp] theorem simplexToHVPolytope_vSet {d : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    (simplexToHVPolytope s).vSet = s.closedSimplex := by
  rw [HVPolytope.vSet_def, simplexToHVPolytope_verts, s.closedSimplex_def]
@[simp] theorem simplexToHVPolytope_hSet {d : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    (simplexToHVPolytope s).hSet = s.closedSimplex :=
  (simplexToHVPolytope s).hSet_eq_vSet.trans (simplexToHVPolytope_vSet s)
private lemma mem_smul_sub_add_iff' {V : Type*} [AddCommGroup V] [Module ℝ V]
    {P : Set V} {r : ℝ} {e w y : V} :
    y ∈ r • (P - {e}) + {w} ↔ ∃ u ∈ P, r • (u - e) + w = y := by
  simp only [Set.mem_add, Set.mem_smul_set, Set.mem_sub, Set.mem_singleton_iff]; constructor
  · rintro ⟨_, ⟨_, ⟨u, hu, _, rfl, rfl⟩, rfl⟩, _, rfl, rfl⟩; exact ⟨u, hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩; exact ⟨r • (u - e), ⟨u - e, ⟨u, hu, e, rfl, rfl⟩, rfl⟩, w, rfl, rfl⟩
private def homothetyAffineMap {V : Type*} [AddCommGroup V] [Module ℝ V] (r : ℝ) (e w : V) :
    V →ᵃ[ℝ] V where
  toFun z := r • (z - e) + w; linear := r • LinearMap.id
  map_vadd' _ _ := by
    simp only [vadd_eq_add, LinearMap.smul_apply, LinearMap.id_apply]
    rw [add_sub_assoc, smul_add]; abel
private lemma homothety_convexHull_range_eq {d k_v : ℕ}
    (verts : Fin k_v → EuclideanSpace ℝ (Fin d)) (r : ℝ) (e w : EuclideanSpace ℝ (Fin d)) :
    r • (convexHull ℝ (Set.range verts) - {e}) + {w} =
      convexHull ℝ (Set.range fun k ↦ r • (verts k - e) + w) := by
  rw [show r • (convexHull ℝ (Set.range verts) - {e}) + {w} =
      homothetyAffineMap r e w '' convexHull ℝ (Set.range verts) by
    ext y; rw [mem_smul_sub_add_iff']; rfl, (homothetyAffineMap r e w).image_convexHull]
  congr 1; ext y; simp only [mem_image, mem_range, exists_exists_eq_and]; rfl
private lemma homothety_vSet_subset_vSet_iff {d k_c k_v m_q n_q : ℕ}
    (E_set : HVPolytope d k_c k_v) (Q_set : HVPolytope d m_q n_q) (r : ℝ)
    (e w : EuclideanSpace ℝ (Fin d)) :
    r • (E_set.vSet - {e}) + {w} ⊆ Q_set.vSet ↔ ∀ (i : Fin m_q) (k : Fin k_v),
      (Q_set.A *ᵥ (w.ofLp + r • (E_set.verts k - e).ofLp)) i ≤ Q_set.b i := by
  rw [HVPolytope.vSet_def, homothety_convexHull_range_eq, ← Q_set.hSet_eq_vSet]
  refine ⟨fun h i k ↦ ?_, fun h ↦ convexHull_min ?_ (Q_set.hSet_eq_vSet ▸ Q_set.convex_vSet)⟩
  · simpa [add_comm] using
      (HVPolytope.mem_hSet_iff.mp (h (subset_convexHull ℝ _ (mem_range_self k)))) i
  · rintro _ ⟨k, rfl⟩
    exact HVPolytope.mem_hSet_iff.mpr fun i ↦ by simpa [add_comm] using h i k
private lemma forall_finProd_eq_iff {m n : ℕ} (P : Fin (m * n) → Prop) :
    (∀ idx : Fin (m * n), P idx) ↔ ∀ (i : Fin m) (k : Fin n), P (finProdFinEquiv (i, k)) :=
  ⟨fun h i k ↦ h _, fun h idx ↦ by
    obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective idx; exact h i k⟩

/-- Exact H/V polytope update under homothety and translation $r \cdot (P - \{e\}) + \{w\}$ for
any $r \ge 0$. -/
noncomputable def HVPolytope.homothetyTranslate {d k_c k_v : ℕ} (P : HVPolytope d k_c k_v)
    {r : ℝ} (hr : 0 ≤ r) (e w : EuclideanSpace ℝ (Fin d)) : HVPolytope d k_c k_v where
  A := P.A; b := r • P.b + P.A *ᵥ (w.ofLp - r • e.ofLp)
  verts := fun k ↦ r • (P.verts k - e) + w; verts_pos := P.verts_pos
  h_eq_v := by
    rw [← homothety_convexHull_range_eq, ← HVPolytope.vSet_def, ← P.hSet_eq_vSet]
    ext y; rw [mem_smul_sub_add_iff']
    change (∃ y₀ ∈ P.A.halfspacePolyhedron (r • P.b + P.A *ᵥ (w.ofLp - r • e.ofLp)),
      WithLp.toLp 2 y₀ = y) ↔ _; constructor
    · rintro ⟨y₀, hy₀, rfl⟩
      have hy_le := Matrix.mem_halfspacePolyhedron_iff.mp hy₀
      simp only [Pi.le_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hy_le
      rcases hr.eq_or_lt with rfl | hr_pos
      · obtain ⟨u₀, hu₀⟩ := P.vSet_nonempty
        obtain ⟨R, hR⟩ := P.isCompact_vSet.isBounded.exists_norm_le
        have hdiff0 : WithLp.toLp 2 y₀ - w = 0 := by
          by_contra hv0
          let v := WithLp.toLp 2 y₀ - w; let t := (max R 0 + ‖u₀‖ + 1) / ‖v‖
          have ht_pos : 0 < t := div_pos (by positivity) (norm_pos_iff.mpr hv0)
          have hyw : ∀ i, (P.A *ᵥ (y₀ - w.ofLp)) i ≤ 0 := fun i ↦ by
            rw [Matrix.mulVec_sub]; exact sub_nonpos.mpr (by simpa using hy_le i)
          have hmem : u₀ + t • v ∈ P.vSet :=
            P.hSet_eq_vSet ▸ HVPolytope.mem_hSet_iff.mpr fun i ↦ by
              simpa [v, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub, WithLp.ofLp_toLp,
                Matrix.mulVec_add, Matrix.mulVec_smul] using add_le_add
                ((HVPolytope.mem_hSet_iff.mp (P.hSet_eq_vSet ▸ hu₀)) i)
                (mul_nonpos_of_nonneg_of_nonpos ht_pos.le (hyw i))
          have htri : ‖t • v‖ ≤ ‖u₀ + t • v‖ + ‖u₀‖ := by
            simpa [add_sub_cancel_left] using norm_sub_le (u₀ + t • v) u₀
          rw [norm_smul, Real.norm_of_nonneg ht_pos.le,
            div_mul_cancel₀ _ (norm_pos_iff.mpr hv0).ne'] at htri
          linarith [hR (u₀ + t • v) hmem, le_max_left R 0]
        exact ⟨u₀, P.hSet_eq_vSet ▸ hu₀, by simp [sub_eq_zero.mp hdiff0]⟩
      · refine ⟨r⁻¹ • (WithLp.toLp 2 y₀ - w) + e, HVPolytope.mem_hSet_iff.mpr fun i ↦ ?_,
          by simp [smul_smul, mul_inv_cancel₀ hr_pos.ne']⟩
        rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub, WithLp.ofLp_toLp,
          Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        refine (mul_le_mul_iff_right₀ hr_pos).mp ?_
        rw [show r * (r⁻¹ * (P.A *ᵥ (y₀ - w.ofLp)) i + (P.A *ᵥ e.ofLp) i) =
            (P.A *ᵥ y₀) i - (P.A *ᵥ (w.ofLp - r • e.ofLp)) i by
          rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul, Matrix.mulVec_sub,
            Matrix.mulVec_sub, Matrix.mulVec_smul]
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring]
        linarith [hy_le i]
    · rintro ⟨u, hu, rfl⟩
      refine ⟨(r • (u - e) + w).ofLp, fun i ↦ ?_, WithLp.toLp_ofLp 2 _⟩
      rw [show (r • (u - e) + w).ofLp = r • u.ofLp + (w.ofLp - r • e.ofLp) by
        simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub, smul_sub]; abel,
        Matrix.mulVec_add, Matrix.mulVec_smul]
      exact add_le_add (mul_le_mul_of_nonneg_left ((HVPolytope.mem_hSet_iff.mp hu) i) hr) le_rfl
@[simp] theorem HVPolytope.homothetyTranslate_A {d k_c k_v : ℕ} (P : HVPolytope d k_c k_v)
    {r : ℝ} (hr : 0 ≤ r) (e w : EuclideanSpace ℝ (Fin d)) :
    (P.homothetyTranslate hr e w).A = P.A := by rfl
@[simp] theorem HVPolytope.homothetyTranslate_b {d k_c k_v : ℕ} (P : HVPolytope d k_c k_v)
    {r : ℝ} (hr : 0 ≤ r) (e w : EuclideanSpace ℝ (Fin d)) :
    (P.homothetyTranslate hr e w).b = r • P.b + P.A *ᵥ (w.ofLp - r • e.ofLp) := by rfl
@[simp] theorem HVPolytope.homothetyTranslate_verts {d k_c k_v : ℕ} (P : HVPolytope d k_c k_v)
    {r : ℝ} (hr : 0 ≤ r) (e w : EuclideanSpace ℝ (Fin d)) (k : Fin k_v) :
    (P.homothetyTranslate hr e w).verts k = r • (P.verts k - e) + w := by rfl
@[simp] theorem HVPolytope.homothetyTranslate_vSet {d k_c k_v : ℕ} (P : HVPolytope d k_c k_v)
    {r : ℝ} (hr : 0 ≤ r) (e w : EuclideanSpace ℝ (Fin d)) :
    (P.homothetyTranslate hr e w).vSet = r • (P.vSet - {e}) + {w} := by
  have hv : (P.homothetyTranslate hr e w).verts = fun k ↦ r • (P.verts k - e) + w := by rfl
  rw [HVPolytope.vSet_def, hv, ← homothety_convexHull_range_eq, ← HVPolytope.vSet_def]
@[simp] theorem HVPolytope.homothetyTranslate_hSet {d k_c k_v : ℕ} (P : HVPolytope d k_c k_v)
    {r : ℝ} (hr : 0 ≤ r) (e w : EuclideanSpace ℝ (Fin d)) :
    (P.homothetyTranslate hr e w).hSet = r • (P.vSet - {e}) + {w} :=
  (P.homothetyTranslate hr e w).hSet_eq_vSet.trans (P.homothetyTranslate_vSet hr e w)
end HVPolytope

/-! ### Exact Linear System for the Tracing Map -/

section TracingLinearSystem
variable {S A : Type*} {E : Environment S A} {d : ℕ} [Finite S]
/-- $(d + 1) \times (d + 1)$ matrix whose columns are $[Q^{\pi_i}(s, a), 1]$, encoding the
barycentric linear system for the tracing map $\rho_{s,a,s'}$. -/
noncomputable def tracingMatrix (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) (a : A) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun r i ↦ Fin.snoc (α := fun _ ↦ ℝ) (markovActionVal (R i) f s a).ofLp 1 r
theorem tracingMatrix_def (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) (a : A) : tracingMatrix R f s a = Matrix.of fun r i ↦
      Fin.snoc (α := fun _ ↦ ℝ) (markovActionVal (R i) f s a).ofLp 1 r := by rfl
@[simp] theorem tracingMatrix_apply (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) (a : A) (r i : Fin (d + 1)) : tracingMatrix R f s a r i =
      Fin.snoc (α := fun _ ↦ ℝ) (markovActionVal (R i) f s a).ofLp 1 r := by rfl
theorem tracingMatrix_mulVec_eq_snoc_iff (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) (a : A) (lam : Fin (d + 1) → ℝ) (e : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    tracingMatrix R f s a *ᵥ lam = Fin.snoc (α := fun _ ↦ ℝ) e.ofLp c ↔
      (∑ i : Fin (d + 1), lam i • markovActionVal (R i) f s a = e) ∧
        (∑ i : Fin (d + 1), lam i = c) := by
  refine ⟨fun h ↦ ⟨WithLp.ofLp_injective 2 (funext fun j ↦ ?_), ?_⟩, fun ⟨hvec, hc⟩ ↦ ?_⟩
  · simpa [tracingMatrix_apply, Matrix.mulVec, dotProduct, Fin.snoc_castSucc, mul_comm] using
      congrFun h (Fin.castSucc j)
  · simpa [tracingMatrix_apply, Matrix.mulVec, dotProduct, Fin.snoc_last] using
      congrFun h (Fin.last d)
  · ext r; induction r using Fin.lastCases with
    | last => simpa [tracingMatrix_apply, Matrix.mulVec, dotProduct, Fin.snoc_last] using hc
    | cast j => simpa [tracingMatrix_apply, Matrix.mulVec, dotProduct, Fin.snoc_castSucc,
        mul_comm] using congrFun (congrArg WithLp.ofLp hvec) j
theorem tracingMatrix_det_ne_zero {R : Fin (d + 1) → MarkovPolicy E} {f : EvalFn E d}
    {s : E.NonTerminal} {a : A} (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a)) :
    (tracingMatrix R f s a).det ≠ 0 := by
  intro hdet
  obtain ⟨lam, hlam_ne, hlam_eq⟩ := (tracingMatrix R f s a).exists_mulVec_eq_zero_iff.mpr hdet
  obtain ⟨hvec, hsum⟩ := (tracingMatrix_mulVec_eq_snoc_iff R f s a lam 0 0).mp
    (by rw [hlam_eq]; ext r; induction r using Fin.lastCases <;> simp)
  have hcomb : ∑ i : Fin d, lam i.succ •
      (markovActionVal (R i.succ) f s a - markovActionVal (R 0) f s a) = 0 := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    rw [Fin.sum_univ_succ] at hvec hsum
    rw [eq_neg_of_add_eq_zero_right hvec, eq_neg_of_add_eq_zero_right hsum,
      neg_smul, sub_neg_eq_add, neg_add_cancel]
  have hsucc : ∀ i : Fin d, lam i.succ = 0 := (Fintype.linearIndependent_iff.mp
    ((affineIndependent_iff_linearIndependent_sub_zero _).mp hQ)) _ hcomb
  exact hlam_ne (funext fun i ↦ Fin.cases
    (by rw [Fin.sum_univ_succ] at hsum; simpa [hsucc] using hsum) hsucc i)
theorem isUnit_tracingMatrix {R : Fin (d + 1) → MarkovPolicy E} {f : EvalFn E d}
    {s : E.NonTerminal} {a : A} (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a)) :
    IsUnit (tracingMatrix R f s a) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit (tracingMatrix_det_ne_zero hQ))
private lemma tracingMatrix_mulVec_coord {R : Fin (d + 1) → MarkovPolicy E} {f : EvalFn E d}
    {s : E.NonTerminal} {a : A} (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    (e : EuclideanSpace ℝ (Fin d)) :
    tracingMatrix R f s a *ᵥ (fun i ↦ (refActionAffineBasis hQ).coord i e) =
      Fin.snoc (α := fun _ ↦ ℝ) e.ofLp 1 :=
  (tracingMatrix_mulVec_eq_snoc_iff R f s a _ e 1).mpr
    ⟨by simpa [refActionAffineBasis_apply] using
      (refActionAffineBasis hQ).linear_combination_coord_eq_self e,
      (refActionAffineBasis hQ).sum_coord_apply_eq_one e⟩
theorem tracingMap_eq_sum_of_mulVec {R : Fin (d + 1) → MarkovPolicy E} {f : EvalFn E d}
    {s : E.NonTerminal} {a : A} (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    (s' : S) {lam : Fin (d + 1) → ℝ} {e : EuclideanSpace ℝ (Fin d)}
    (hlam : tracingMatrix R f s a *ᵥ lam = Fin.snoc (α := fun _ ↦ ℝ) e.ofLp 1) :
    (∀ i : Fin (d + 1), lam i = (refActionAffineBasis hQ).coord i e) ∧
      tracingMap hQ s' e = ∑ i : Fin (d + 1), lam i • markovStateVal (R i) f s' := by
  have hdiff : lam - (fun i ↦ (refActionAffineBasis hQ).coord i e) = 0 := by
    by_contra hne
    exact tracingMatrix_det_ne_zero hQ ((tracingMatrix R f s a).exists_mulVec_eq_zero_iff.mp
      ⟨_, hne, by rw [Matrix.mulVec_sub, hlam, tracingMatrix_mulVec_coord hQ e, sub_self]⟩)
  have heq : ∀ i, lam i = (refActionAffineBasis hQ).coord i e :=
    fun i ↦ sub_eq_zero.mp (congrFun hdiff i)
  exact ⟨heq, by rw [tracingMap_eq_sum_coord]; exact Finset.sum_congr rfl fun i _ ↦ by rw [heq i]⟩
theorem existsUnique_tracingMatrix_mulVec {R : Fin (d + 1) → MarkovPolicy E} {f : EvalFn E d}
    {s : E.NonTerminal} {a : A} (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    (s' : S) (e : EuclideanSpace ℝ (Fin d)) : ∃! lam : Fin (d + 1) → ℝ,
      tracingMatrix R f s a *ᵥ lam = Fin.snoc (α := fun _ ↦ ℝ) e.ofLp 1 ∧
        tracingMap hQ s' e = ∑ i : Fin (d + 1), lam i • markovStateVal (R i) f s' :=
  ⟨fun i ↦ (refActionAffineBasis hQ).coord i e,
    ⟨tracingMatrix_mulVec_coord hQ e, tracingMap_eq_sum_coord hQ s' e⟩,
    fun _ ⟨hlam, _⟩ ↦ funext fun i ↦ (tracingMap_eq_sum_of_mulVec hQ s' hlam).1 i⟩
end TracingLinearSystem

private lemma forall_fin1_iff {P : Fin 1 → Prop} : (∀ j : Fin 1, P j) ↔ P 0 :=
  ⟨fun h ↦ h 0, fun h j ↦ by simpa [Fin.eq_zero j] using h⟩
private lemma isIneqPrimalOptimal_neg_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {c : Fin n → ℝ} {val : (Fin n → ℝ) → ℝ} (hc : ∀ x, c ⬝ᵥ x = -val x)
    {P : (Fin n → ℝ) → Prop} (hfeas : ∀ x, IsIneqPrimalFeasible A b x ↔ P x) (x : Fin n → ℝ) :
    IsIneqPrimalOptimal A b c x ↔ P x ∧ ∀ x', P x' → val x' ≤ val x := by
  simp only [isIneqPrimalOptimal_iff, hfeas, hc, neg_le_neg_iff]
private lemma isIneqPrimalOptimal_pos_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {c : Fin n → ℝ} {val : (Fin n → ℝ) → ℝ} (hc : ∀ x, c ⬝ᵥ x = val x)
    {P : (Fin n → ℝ) → Prop} (hfeas : ∀ x, IsIneqPrimalFeasible A b x ↔ P x) (x : Fin n → ℝ) :
    IsIneqPrimalOptimal A b c x ↔ P x ∧ ∀ x', P x' → val x ≤ val x' := by
  simp only [isIneqPrimalOptimal_iff, hfeas, hc]

/-! ### Chebyshev Center LP Reduction (`Fin (k_c + 1) × Fin (d + 1)`) -/

section ChebyshevLP
/-- $(k_c + 1) \times (d + 1)$ inequality-LP matrix for the Chebyshev center of `P`. -/
noncomputable def chebyshevMatrix {d k_c k_v : ℕ} (P : HVPolytope d k_c k_v) :
    Matrix (Fin (k_c + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.lastCases (motive := fun _ ↦ ℝ)
    (Fin.lastCases (motive := fun _ ↦ ℝ) 1 (fun _ ↦ 0) j)
    (fun i₀ ↦ Fin.lastCases (motive := fun _ ↦ ℝ)
      (-‖WithLp.toLp 2 (P.A i₀)‖) (fun j₀ ↦ -(P.A i₀ j₀)) j) i
theorem chebyshevMatrix_def {d k_c k_v : ℕ} (P : HVPolytope d k_c k_v) :
    chebyshevMatrix P = Matrix.of fun i j ↦ Fin.lastCases (motive := fun _ ↦ ℝ)
      (Fin.lastCases (motive := fun _ ↦ ℝ) 1 (fun _ ↦ 0) j)
      (fun i₀ ↦ Fin.lastCases (motive := fun _ ↦ ℝ)
        (-‖WithLp.toLp 2 (P.A i₀)‖) (fun j₀ ↦ -(P.A i₀ j₀)) j) i := by rfl

/-- Right-hand side vector for the Chebyshev-center inequality LP of `P`. -/
noncomputable def chebyshevRHS {d k_c k_v : ℕ} (P : HVPolytope d k_c k_v) : Fin (k_c + 1) → ℝ :=
  Fin.snoc (α := fun _ ↦ ℝ) (fun i₀ ↦ P.A i₀ ⬝ᵥ P.coordLowerBound - P.b i₀) 0
theorem chebyshevRHS_def {d k_c k_v : ℕ} (P : HVPolytope d k_c k_v) :
    chebyshevRHS P =
      Fin.snoc (α := fun _ ↦ ℝ) (fun i₀ ↦ P.A i₀ ⬝ᵥ P.coordLowerBound - P.b i₀) 0 := by rfl

/-- Cost vector minimizing `-r` (maximizing ball radius `r`) in the Chebyshev-center LP. -/
def chebyshevObj (d : ℕ) : Fin (d + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) 0 (-1)
theorem chebyshevObj_def (d : ℕ) :
    chebyshevObj d = Fin.snoc (α := fun _ ↦ ℝ) 0 (-1) := by rfl
@[simp] theorem chebyshevObj_dotProduct {d : ℕ} (x : Fin (d + 1) → ℝ) :
    chebyshevObj d ⬝ᵥ x = -x (Fin.last d) := by
  rw [chebyshevObj_def, dotProduct, Fin.sum_univ_castSucc]; simp

/-- Decoded Chebyshev center point $z = l + u \in \mathbb{R}^d$ from shifted LP coordinates. -/
noncomputable def chebyshevCenter {d k_c k_v : ℕ} (P : HVPolytope d k_c k_v)
    (x : Fin (d + 1) → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (P.coordLowerBound + fun j : Fin d ↦ x (Fin.castSucc j))
theorem chebyshevCenter_def {d k_c k_v : ℕ} (P : HVPolytope d k_c k_v) (x : Fin (d + 1) → ℝ) :
    chebyshevCenter P x =
      WithLp.toLp 2 (P.coordLowerBound + fun j : Fin d ↦ x (Fin.castSucc j)) := by rfl
private lemma closedBall_subset_hSet_iff {d k_c k_v : ℕ} (P : HVPolytope d k_c k_v)
    {z : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 ≤ r) :
    Metric.closedBall z r ⊆ P.hSet ↔ ∀ i : Fin k_c,
      inner ℝ (WithLp.toLp 2 (P.A i)) z + ‖WithLp.toLp 2 (P.A i)‖ * r ≤ P.b i := by
  refine ⟨fun hsub i ↦ ?_, fun hball y hy ↦ P.mem_hSet_iff_inner.mpr fun i ↦ ?_⟩
  · let a : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (P.A i)
    by_cases ha : a = 0
    · simpa [a, ha] using P.mem_hSet_iff_inner.mp (hsub (Metric.mem_closedBall_self hr)) i
    · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
      have hy := P.mem_hSet_iff_inner.mp (hsub
        (show z + (r / ‖a‖) • a ∈ Metric.closedBall z r by
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (div_nonneg hr ha_pos.le), div_mul_cancel₀ _ ha_pos.ne'])) i
      simp only [inner_add_right, inner_smul_right] at hy
      change inner ℝ (WithLp.toLp 2 (P.A i)) z + r / ‖a‖ * inner ℝ a a ≤ P.b i at hy
      rw [real_inner_self_eq_norm_sq, sq, ← mul_assoc, div_mul_cancel₀ _ ha_pos.ne'] at hy
      linarith
  · rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have hcs := (real_inner_le_norm (WithLp.toLp 2 (P.A i)) (y - z)).trans
      (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
    rw [inner_sub_right] at hcs; linarith [hball i]
private lemma chebyshevMatrix_mulVec_castSucc {d k_c k_v : ℕ} (P : HVPolytope d k_c k_v)
    (x : Fin (d + 1) → ℝ) (i₀ : Fin k_c) : (chebyshevMatrix P *ᵥ x) (Fin.castSucc i₀) =
      -(P.A i₀ ⬝ᵥ fun j : Fin d ↦ x (Fin.castSucc j)) -
        ‖WithLp.toLp 2 (P.A i₀)‖ * x (Fin.last d) := by
  rw [chebyshevMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  simp only [Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last, neg_mul]
  rw [Finset.sum_neg_distrib]; rfl
private lemma chebyshevMatrix_mulVec_last {d k_c k_v : ℕ} (P : HVPolytope d k_c k_v)
    (x : Fin (d + 1) → ℝ) : (chebyshevMatrix P *ᵥ x) (Fin.last k_c) = x (Fin.last d) := by
  rw [chebyshevMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]; simp
theorem isIneqPrimalFeasible_chebyshev_iff {d k_c k_v : ℕ} (P : HVPolytope d k_c k_v)
    (x : Fin (d + 1) → ℝ) : IsIneqPrimalFeasible (chebyshevMatrix P) (chebyshevRHS P) x ↔
      (∀ j : Fin d, 0 ≤ x (Fin.castSucc j)) ∧ 0 ≤ x (Fin.last d) ∧
        Metric.closedBall (chebyshevCenter P x) (x (Fin.last d)) ⊆ P.hSet := by
  rw [isIneqPrimalFeasible_iff]; refine ⟨fun ⟨hAx, hx0⟩ ↦ ⟨fun j ↦ hx0 (Fin.castSucc j),
      hx0 (Fin.last d), (closedBall_subset_hSet_iff P (hx0 (Fin.last d))).mpr fun i₀ ↦ ?_⟩,
    fun ⟨hu0, hr0, hball⟩ ↦ ⟨Fin.lastCases ?_ fun i₀ ↦ ?_, Fin.lastCases hr0 hu0⟩⟩
  · have hi := hAx (Fin.castSucc i₀)
    rw [chebyshevMatrix_mulVec_castSucc, chebyshevRHS_def, Fin.snoc_castSucc] at hi
    rw [chebyshevCenter_def, ← dotProduct_ofLp_eq_inner, WithLp.ofLp_toLp, dotProduct_add]
    linarith
  · rw [chebyshevMatrix_mulVec_last, chebyshevRHS_def, Fin.snoc_last]; exact hr0
  · rw [chebyshevMatrix_mulVec_castSucc, chebyshevRHS_def, Fin.snoc_castSucc]
    have hi := (closedBall_subset_hSet_iff P hr0).mp hball i₀
    rw [chebyshevCenter_def, ← dotProduct_ofLp_eq_inner, WithLp.ofLp_toLp, dotProduct_add] at hi
    linarith
theorem isIneqPrimalFeasible_chebyshev_of_closedBall {d k_c k_v : ℕ} (P : HVPolytope d k_c k_v)
    {z : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 ≤ r) (hball : Metric.closedBall z r ⊆ P.hSet) :
    let x := Fin.snoc (α := fun _ ↦ ℝ) (z.ofLp - P.coordLowerBound) r
    IsIneqPrimalFeasible (chebyshevMatrix P) (chebyshevRHS P) x ∧
      chebyshevCenter P x = z ∧ x (Fin.last d) = r := by
  intro x
  have hu0 : ∀ j : Fin d, 0 ≤ x (Fin.castSucc j) := fun j ↦ by
    simp only [x, Fin.snoc_castSucc, Pi.sub_apply, sub_nonneg]
    exact P.coordLowerBound_le_of_mem_vSet
      (P.hSet_eq_vSet ▸ hball (Metric.mem_closedBall_self hr)) j
  have hc : chebyshevCenter P x = z := chebyshevCenter_def P x ▸ WithLp.ofLp_injective 2
    (funext fun j ↦ by simp [x, Fin.snoc_castSucc])
  exact ⟨(isIneqPrimalFeasible_chebyshev_iff P x).mpr
    ⟨hu0, by simpa [x] using hr, by simpa [x, hc] using hball⟩, hc, by simp [x]⟩
theorem isIneqPrimalOptimal_chebyshev_iff {d k_c k_v : ℕ} (P : HVPolytope d k_c k_v)
    (x : Fin (d + 1) → ℝ) :
    IsIneqPrimalOptimal (chebyshevMatrix P) (chebyshevRHS P) (chebyshevObj d) x ↔
      (∀ j : Fin d, 0 ≤ x (Fin.castSucc j)) ∧ 0 ≤ x (Fin.last d) ∧
        Metric.closedBall (chebyshevCenter P x) (x (Fin.last d)) ⊆ P.hSet ∧
        ∀ (z : EuclideanSpace ℝ (Fin d)) (r : ℝ),
          0 ≤ r → Metric.closedBall z r ⊆ P.hSet → r ≤ x (Fin.last d) := by
  rw [isIneqPrimalOptimal_neg_iff chebyshevObj_dotProduct (isIneqPrimalFeasible_chebyshev_iff P)]
  exact ⟨fun ⟨⟨hu, hr, hb⟩, hmax⟩ ↦ ⟨hu, hr, hb, fun z r hr' hzb ↦ by
      obtain ⟨hx', -, hrl⟩ := isIneqPrimalFeasible_chebyshev_of_closedBall P hr' hzb
      simpa [hrl] using hmax _ ((isIneqPrimalFeasible_chebyshev_iff P _).mp hx')⟩,
    fun ⟨hu, hr, hb, hmax⟩ ↦ ⟨⟨hu, hr, hb⟩, fun x' ⟨_, hr', hb'⟩ ↦ hmax _ _ hr' hb'⟩⟩
theorem exists_isIneqPrimalOptimal_chebyshev {d k_c k_v : ℕ} (hd : 1 ≤ d)
    (P : HVPolytope d k_c k_v) : ∃ x : Fin (d + 1) → ℝ,
      IsIneqPrimalOptimal (chebyshevMatrix P) (chebyshevRHS P) (chebyshevObj d) x ∧
        chebyshevCenter P x ∈ P.vSet := by
  obtain ⟨B, hB⟩ := P.isCompact_vSet.isBounded.exists_norm_le
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  obtain ⟨x, -, hxopt, -⟩ := exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_bddBelow
    ⟨_, (isIneqPrimalFeasible_chebyshev_of_closedBall P (z := P.verts ⟨0, P.verts_pos⟩)
      (r := 0) le_rfl (by simpa using P.verts_mem_hSet ⟨0, P.verts_pos⟩)).1⟩
    (⟨-(2 * B), fun _ ⟨x, hx, hxq⟩ ↦ by
      subst hxq; obtain ⟨-, hr0, hball⟩ := (isIneqPrimalFeasible_chebyshev_iff P x).mp hx
      have hzB := hB _ (P.hSet_eq_vSet ▸ hball (Metric.mem_closedBall_self hr0))
      have hzeB := hB (chebyshevCenter P x + x (Fin.last d) • e₀)
        (P.hSet_eq_vSet ▸ hball (by simp [Metric.mem_closedBall, dist_eq_norm,
          add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr0, he₀]))
      have h1 : x (Fin.last d) ≤ ‖chebyshevCenter P x + x (Fin.last d) • e₀‖ +
          ‖chebyshevCenter P x‖ := by
        simpa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr0, he₀] using
          norm_sub_le (chebyshevCenter P x + x (Fin.last d) • e₀) (chebyshevCenter P x)
      dsimp only; rw [chebyshevObj_dotProduct]; linarith⟩ :
      BddBelow ((chebyshevObj d ⬝ᵥ ·) '' _))
  obtain ⟨-, hr0, hball, -⟩ := (isIneqPrimalOptimal_chebyshev_iff P x).mp hxopt
  exact ⟨x, hxopt, P.hSet_eq_vSet ▸ hball (Metric.mem_closedBall_self hr0)⟩
end ChebyshevLP

/-! ### Action-to-State Shrinking LP Reduction (`Fin ((d + 1) * k_v + 1) × Fin 1`) -/

section StateShrinkLP
variable {S A : Type*} {E : Environment S A} {d k_c k_v : ℕ} [Finite S]
private lemma mulVec_add_smul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) (c : ℝ) (i : Fin m) :
    (A *ᵥ (u + c • v).ofLp) i = (A *ᵥ u.ofLp) i + c * (A *ᵥ v.ofLp) i := by
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- $((d + 1) k_v + 1) \times 1$ constraint matrix for the action-to-state shrinking factor LP,
encoding $r \cdot (\mathcal{E}_a - \{e\}) + \{w\} \subseteq \mathcal{V}^{\mathcal{R}}(s')$ and
$r \le 1$. -/
noncomputable def stateShrinkMatrix (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    {s' : S} (hV : AffineIndependent ℝ (fun i ↦ markovStateVal (R i) f s'))
    (E_a : HVPolytope d k_c k_v) (e : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin ((d + 1) * k_v + 1)) (Fin 1) ℝ :=
  Matrix.of fun idx _ ↦ Fin.lastCases (motive := fun _ ↦ ℝ) (-1) (fun idx₀ ↦
    let ik := finProdFinEquiv.symm idx₀;
    -(((simplexToHVPolytope (refStateAffineSimplex hV)).A *ᵥ (E_a.verts ik.2 - e).ofLp) ik.1))
    idx
theorem stateShrinkMatrix_def (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    {s' : S} (hV : AffineIndependent ℝ (fun i ↦ markovStateVal (R i) f s'))
    (E_a : HVPolytope d k_c k_v) (e : EuclideanSpace ℝ (Fin d)) :
    stateShrinkMatrix R f hV E_a e = Matrix.of fun idx _ ↦
      Fin.lastCases (motive := fun _ ↦ ℝ) (-1) (fun idx₀ ↦ let ik := finProdFinEquiv.symm idx₀;
        -(((simplexToHVPolytope (refStateAffineSimplex hV)).A *ᵥ
          (E_a.verts ik.2 - e).ofLp) ik.1)) idx := by rfl

/-- Right-hand side vector for the action-to-state shrinking factor LP. -/
noncomputable def stateShrinkRHS (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    {s' : S} (hV : AffineIndependent ℝ (fun i ↦ markovStateVal (R i) f s'))
    (k_v : ℕ) (w : EuclideanSpace ℝ (Fin d)) : Fin ((d + 1) * k_v + 1) → ℝ :=
  let P_V := simplexToHVPolytope (refStateAffineSimplex hV)
  Fin.snoc (α := fun _ ↦ ℝ) (fun idx₀ ↦
    let ik := finProdFinEquiv.symm idx₀; (P_V.A *ᵥ w.ofLp) ik.1 - P_V.b ik.1) (-1)
theorem stateShrinkRHS_def (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    {s' : S} (hV : AffineIndependent ℝ (fun i ↦ markovStateVal (R i) f s'))
    (k_v : ℕ) (w : EuclideanSpace ℝ (Fin d)) : stateShrinkRHS R f hV k_v w =
      let P_V := simplexToHVPolytope (refStateAffineSimplex hV)
      Fin.snoc (α := fun _ ↦ ℝ) (fun idx₀ ↦ let ik := finProdFinEquiv.symm idx₀;
        (P_V.A *ᵥ w.ofLp) ik.1 - P_V.b ik.1) (-1) := by rfl

/-- Objective vector minimizing `-r` in the 1-variable shrinking LP. -/
def stateShrinkObj : Fin 1 → ℝ := fun _ ↦ -1
theorem stateShrinkObj_def : stateShrinkObj = fun _ : Fin 1 ↦ (-1 : ℝ) := by rfl
@[simp] theorem stateShrinkObj_dotProduct (rVec : Fin 1 → ℝ) :
    stateShrinkObj ⬝ᵥ rVec = -rVec 0 := by simp [stateShrinkObj, dotProduct]
private lemma stateShrinkMatrix_mulVec_castSucc (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    {s' : S} (hV : AffineIndependent ℝ (fun i ↦ markovStateVal (R i) f s'))
    (E_a : HVPolytope d k_c k_v) (e : EuclideanSpace ℝ (Fin d)) (rVec : Fin 1 → ℝ)
    (i : Fin (d + 1)) (k : Fin k_v) :
    (stateShrinkMatrix R f hV E_a e *ᵥ rVec) (Fin.castSucc (finProdFinEquiv (i, k))) =
      -((simplexToHVPolytope (refStateAffineSimplex hV)).A *ᵥ (E_a.verts k - e).ofLp) i *
        rVec 0 := by
  simp only [stateShrinkMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
    Fin.lastCases_castSucc, Equiv.symm_apply_apply]
private lemma stateShrinkMatrix_mulVec_last (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    {s' : S} (hV : AffineIndependent ℝ (fun i ↦ markovStateVal (R i) f s'))
    (E_a : HVPolytope d k_c k_v) (e : EuclideanSpace ℝ (Fin d)) (rVec : Fin 1 → ℝ) :
    (stateShrinkMatrix R f hV E_a e *ᵥ rVec) (Fin.last ((d + 1) * k_v)) = -rVec 0 := by
  simp [stateShrinkMatrix_def, Matrix.mulVec, dotProduct]
theorem isIneqPrimalFeasible_stateShrink_iff (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    {s' : S} (hV : AffineIndependent ℝ (fun i ↦ markovStateVal (R i) f s'))
    (E_a : HVPolytope d k_c k_v) (e w : EuclideanSpace ℝ (Fin d)) (rVec : Fin 1 → ℝ) :
    IsIneqPrimalFeasible (stateShrinkMatrix R f hV E_a e) (stateShrinkRHS R f hV k_v w) rVec ↔
      rVec 0 ∈ Set.Icc (0 : ℝ) 1 ∧ rVec 0 • (E_a.vSet - {e}) + {w} ⊆ refStateSimplex R f s' := by
  let P_V := simplexToHVPolytope (refStateAffineSimplex hV)
  rw [isIneqPrimalFeasible_iff, ← refStateAffineSimplex_closedSimplex hV,
    ← simplexToHVPolytope_vSet _, homothety_vSet_subset_vSet_iff E_a P_V]
  refine ⟨fun ⟨hineq, hnn⟩ ↦ ?_, fun ⟨⟨hr0, hr1⟩, hsub⟩ ↦ ⟨Fin.lastCases ?_ fun idx ↦ ?_,
    forall_fin1_iff.mpr hr0⟩⟩
  · have hl := hineq (Fin.last ((d + 1) * k_v))
    rw [stateShrinkMatrix_mulVec_last, stateShrinkRHS_def, Fin.snoc_last] at hl
    refine ⟨⟨hnn 0, by linarith⟩, fun i k ↦ ?_⟩
    have hi := hineq (Fin.castSucc (finProdFinEquiv (i, k)))
    rw [stateShrinkMatrix_mulVec_castSucc, stateShrinkRHS_def, Fin.snoc_castSucc,
      Equiv.symm_apply_apply] at hi
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    dsimp only [P_V] at hi ⊢; linarith
  · rw [stateShrinkMatrix_mulVec_last, stateShrinkRHS_def, Fin.snoc_last]; linarith
  · obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective idx; have hik := hsub i k
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hik
    rw [stateShrinkMatrix_mulVec_castSucc, stateShrinkRHS_def, Fin.snoc_castSucc,
      Equiv.symm_apply_apply]; dsimp only [P_V] at hik ⊢; linarith
theorem isIneqPrimalOptimal_stateShrink_iff (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    {s' : S} (hV : AffineIndependent ℝ (fun i ↦ markovStateVal (R i) f s'))
    (E_a : HVPolytope d k_c k_v) (e w : EuclideanSpace ℝ (Fin d)) (rVec : Fin 1 → ℝ) :
    IsIneqPrimalOptimal (stateShrinkMatrix R f hV E_a e)
        (stateShrinkRHS R f hV k_v w) stateShrinkObj rVec ↔
      rVec 0 ∈ Set.Icc (0 : ℝ) 1 ∧ rVec 0 • (E_a.vSet - {e}) + {w} ⊆ refStateSimplex R f s' ∧
        ∀ r ∈ Set.Icc (0 : ℝ) 1,
          r • (E_a.vSet - {e}) + {w} ⊆ refStateSimplex R f s' → r ≤ rVec 0 := by
  rw [isIneqPrimalOptimal_neg_iff stateShrinkObj_dotProduct
    (isIneqPrimalFeasible_stateShrink_iff R f hV E_a e w)]
  exact ⟨fun ⟨⟨hr01, hs⟩, hmax⟩ ↦ ⟨hr01, hs, fun r hr01' hs' ↦ hmax (fun _ ↦ r) ⟨hr01', hs'⟩⟩,
    fun ⟨hr01, hs, hmax⟩ ↦ ⟨⟨hr01, hs⟩, fun r' ⟨hr01', hs'⟩ ↦ hmax _ hr01' hs'⟩⟩
theorem eq_stateShrinkFactor_of_isIneqPrimalOptimal
    {R : Fin (d + 1) → MarkovPolicy E} {f : EvalFn E d} {s : E.NonTerminal} {a : A}
    (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    {s' : S} (hV : AffineIndependent ℝ (fun i ↦ markovStateVal (R i) f s'))
    {E_a : HVPolytope d k_c k_v} {e : EuclideanSpace ℝ (Fin d)}
    (he : e ∈ E_a.vSet) (hsub : E_a.vSet ⊆ refActionSimplex R f s a) {rVec : Fin 1 → ℝ}
    (hopt : IsIneqPrimalOptimal (stateShrinkMatrix R f hV E_a e)
      (stateShrinkRHS R f hV k_v (tracingMap hQ s' e)) stateShrinkObj rVec) :
    rVec 0 = stateShrinkFactor hQ E_a.vSet e s' := by
  obtain ⟨hr01, hsub_r, hmax⟩ := (isIneqPrimalOptimal_stateShrink_iff R f hV E_a e _ rVec).mp hopt
  exact ((isGreatest_stateShrinkFactor hQ he hsub s').unique ⟨⟨hr01, hsub_r⟩,
    fun r hr ↦ hmax r hr.1 hr.2⟩).symm
theorem min_one_eq_stateShrinkFactor_of_isIneqPrimalOptimal
    {R : Fin (d + 1) → MarkovPolicy E} {f : EvalFn E d} {s : E.NonTerminal} {a : A}
    (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    {s' : S} (hV : AffineIndependent ℝ (fun i ↦ markovStateVal (R i) f s'))
    {E_a : HVPolytope d k_c k_v} {e : EuclideanSpace ℝ (Fin d)}
    (he : e ∈ E_a.vSet) (hsub : E_a.vSet ⊆ refActionSimplex R f s a) {rVec : Fin 1 → ℝ}
    (hopt : IsIneqPrimalOptimal (stateShrinkMatrix R f hV E_a e)
      (stateShrinkRHS R f hV k_v (tracingMap hQ s' e)) stateShrinkObj rVec) :
    min 1 (rVec 0) = stateShrinkFactor hQ E_a.vSet e s' := by
  have ⟨⟨_, hr1⟩, _, _⟩ := (isIneqPrimalOptimal_stateShrink_iff R f hV E_a e _ rVec).mp hopt
  rw [min_eq_right hr1, eq_stateShrinkFactor_of_isIneqPrimalOptimal hQ hV he hsub hopt]
theorem exists_isIneqPrimalOptimal_stateShrink
    {R : Fin (d + 1) → MarkovPolicy E} {f : EvalFn E d} {s : E.NonTerminal} {a : A}
    (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    {s' : S} (hV : AffineIndependent ℝ (fun i ↦ markovStateVal (R i) f s'))
    {E_a : HVPolytope d k_c k_v} {e : EuclideanSpace ℝ (Fin d)} (he : e ∈ E_a.vSet)
    (hsub : E_a.vSet ⊆ refActionSimplex R f s a) :
    ∃ rVec : Fin 1 → ℝ, IsIneqPrimalOptimal (stateShrinkMatrix R f hV E_a e)
      (stateShrinkRHS R f hV k_v (tracingMap hQ s' e)) stateShrinkObj rVec := by
  let w := tracingMap hQ s' e; have hw_mem := tracingMap_mem_refStateSimplex hQ s' (hsub he)
  obtain ⟨rVec, -, hopt, -⟩ := exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_bddBelow
    ⟨0, (isIneqPrimalFeasible_stateShrink_iff R f hV E_a e w 0).mpr ⟨⟨le_rfl, zero_le_one⟩,
      fun _ hy ↦ by obtain ⟨_, _, rfl⟩ := mem_smul_sub_add_iff'.mp hy; simpa using hw_mem⟩⟩
    (⟨-1, fun _ ⟨rVec, hrVec, hq⟩ ↦ by
      subst hq; dsimp only; rw [stateShrinkObj_dotProduct]
      linarith [((isIneqPrimalFeasible_stateShrink_iff R f hV E_a e w rVec).mp hrVec).1.2]⟩ :
      BddBelow ((stateShrinkObj ⬝ᵥ ·) '' _))
  exact ⟨rVec, hopt⟩
end StateShrinkLP

/-! ### Directional Action Feasibility LP (`Fin (d + 2) × Fin 1`) -/

section DirActionLP
variable {S A : Type*} {E : Environment S A} {d : ℕ} [Finite S]

/-- $(d + 2) \times 1$ constraint matrix testing whether segment $[x, V^{\pi_j}(s)]$ intersects
$\mathcal{Q}^{\mathcal{R}}(s, a)$. -/
noncomputable def dirActionMatrix (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) {a : A} (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin (d + 1)) : Matrix (Fin (d + 2)) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ Fin.lastCases (motive := fun _ ↦ ℝ) (-1) (fun i₀ ↦
    -(((simplexToHVPolytope (refActionAffineSimplex hQ)).A *ᵥ
      (markovStateVal (R j) f s.1 - x).ofLp) i₀)) i
theorem dirActionMatrix_def (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) {a : A} (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin (d + 1)) : dirActionMatrix R f s hQ x j =
      Matrix.of fun i _ ↦ Fin.lastCases (motive := fun _ ↦ ℝ) (-1) (fun i₀ ↦
        -(((simplexToHVPolytope (refActionAffineSimplex hQ)).A *ᵥ
          (markovStateVal (R j) f s.1 - x).ofLp) i₀)) i := by rfl

/-- Right-hand side vector for the directional-action feasibility LP. -/
noncomputable def dirActionRHS (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) {a : A} (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    (x : EuclideanSpace ℝ (Fin d)) : Fin (d + 2) → ℝ :=
  let P_Q := simplexToHVPolytope (refActionAffineSimplex hQ)
  Fin.snoc (α := fun _ ↦ ℝ) (fun i₀ ↦ (P_Q.A *ᵥ x.ofLp) i₀ - P_Q.b i₀) (-1)
theorem dirActionRHS_def (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) {a : A} (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    (x : EuclideanSpace ℝ (Fin d)) : dirActionRHS R f s hQ x =
      let P_Q := simplexToHVPolytope (refActionAffineSimplex hQ)
      Fin.snoc (α := fun _ ↦ ℝ) (fun i₀ ↦ (P_Q.A *ᵥ x.ofLp) i₀ - P_Q.b i₀) (-1) := by rfl
private lemma dirActionMatrix_mulVec_castSucc (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) {a : A} (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin (d + 1)) (tVec : Fin 1 → ℝ) (i₀ : Fin (d + 1)) :
    (dirActionMatrix R f s hQ x j *ᵥ tVec) (Fin.castSucc i₀) =
      -((simplexToHVPolytope (refActionAffineSimplex hQ)).A *ᵥ
        (markovStateVal (R j) f s.1 - x).ofLp) i₀ * tVec 0 := by
  simp [dirActionMatrix_def, Matrix.mulVec, dotProduct]
private lemma dirActionMatrix_mulVec_last (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) {a : A} (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin (d + 1)) (tVec : Fin 1 → ℝ) :
    (dirActionMatrix R f s hQ x j *ᵥ tVec) (Fin.last (d + 1)) = -tVec 0 := by
  simp [dirActionMatrix_def, Matrix.mulVec, dotProduct]
theorem isIneqPrimalFeasible_dirAction_iff (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) {a : A} (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin (d + 1)) (tVec : Fin 1 → ℝ) :
    IsIneqPrimalFeasible (dirActionMatrix R f s hQ x j) (dirActionRHS R f s hQ x) tVec ↔
      tVec 0 ∈ Set.Icc (0 : ℝ) 1 ∧
        x + tVec 0 • (markovStateVal (R j) f s.1 - x) ∈ refActionSimplex R f s a := by
  let P_Q := simplexToHVPolytope (refActionAffineSimplex hQ)
  rw [isIneqPrimalFeasible_iff, ← refActionAffineSimplex_closedSimplex hQ,
    ← simplexToHVPolytope_hSet _, HVPolytope.mem_hSet_iff, Pi.le_def]
  refine ⟨fun ⟨hineq, hnn⟩ ↦ ⟨⟨hnn 0, ?_⟩, fun i₀ ↦ ?_⟩,
    fun ⟨⟨h0, h1⟩, hmem⟩ ↦ ⟨Fin.lastCases ?_ fun i₀ ↦ ?_, forall_fin1_iff.mpr h0⟩⟩
  · have hlast := hineq (Fin.last (d + 1))
    rw [dirActionMatrix_mulVec_last, dirActionRHS_def, Fin.snoc_last] at hlast; linarith
  · have hi := hineq (Fin.castSucc i₀)
    rw [dirActionMatrix_mulVec_castSucc, dirActionRHS_def, Fin.snoc_castSucc] at hi
    rw [mulVec_add_smul]; dsimp only [P_Q] at hi ⊢; linarith
  · rw [dirActionMatrix_mulVec_last, dirActionRHS_def, Fin.snoc_last]; linarith
  · have hi := hmem i₀; rw [mulVec_add_smul] at hi
    rw [dirActionMatrix_mulVec_castSucc, dirActionRHS_def, Fin.snoc_castSucc]
    dsimp only [P_Q] at hi ⊢; linarith
theorem exists_isIneqPrimalFeasible_dirAction_iff (R : Fin (d + 1) → MarkovPolicy E)
    (f : EvalFn E d) (s : E.NonTerminal) {a : A}
    (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin (d + 1)) :
    (∃ tVec, IsIneqPrimalFeasible (dirActionMatrix R f s hQ x j)
        (dirActionRHS R f s hQ x) tVec) ↔ a ∈ directionalActionSet R f s x j.succ := by
  rw [directionalActionSet_succ, Set.mem_ofPred_eq]
  simp only [isIneqPrimalFeasible_dirAction_iff]
  refine ⟨fun ⟨tVec, ⟨ht0, ht1⟩, hmem⟩ ↦ ⟨_, hmem, 1 - tVec 0, tVec 0, sub_nonneg.mpr ht1, ht0,
      sub_add_cancel 1 _, by rw [sub_smul, one_smul, smul_sub]; abel⟩,
    fun ⟨y, hyQ, a₀, b₀, _, hb₀, hab₀, hy_eq⟩ ↦ ⟨fun _ ↦ b₀, ⟨hb₀, by linarith⟩, ?_⟩⟩
  rwa [show x + b₀ • (markovStateVal (R j) f s.1 - x) = y by
    rw [← hy_eq, show a₀ = 1 - b₀ by linarith, sub_smul, one_smul, smul_sub]; abel]
end DirActionLP

/-! ### Action Shrinking `(r, ℓ)` LP and `ℓ`-Minimization LP -/

section ActionShrinkDistLPs
variable {S A : Type*} {E : Environment S A} {d k_c k_v : ℕ} [Finite S]
private lemma mulVec_ofLp_add_smul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) (c : ℝ) (i : Fin m) :
    (A *ᵥ (u.ofLp + c • v.ofLp)) i = (A *ᵥ u.ofLp) i + c * (A *ᵥ v.ofLp) i := by
  rw [← WithLp.ofLp_smul, ← WithLp.ofLp_add, mulVec_add_smul]
private lemma mulVec_smul_add {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (c : ℝ)
    (v u : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (A *ᵥ (c • v + u).ofLp) i = c * (A *ᵥ v.ofLp) i + (A *ᵥ u.ofLp) i := by
  rw [add_comm, mulVec_add_smul, add_comm]

/-- $((d + 1) k_v + 1) \times 2$ constraint matrix for jointly optimizing $(r, \ell) \ge 0$ in
action-aspiration shifting and shrinking. -/
noncomputable def actionShrinkDistLPMatrix (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) {a : A} (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    (E_s : HVPolytope d k_c k_v) (x : EuclideanSpace ℝ (Fin d)) (dir : Fin (d + 2)) :
    Matrix (Fin ((d + 1) * k_v + 1)) (Fin 2) ℝ :=
  let P_Q := simplexToHVPolytope (refActionAffineSimplex hQ)
  Matrix.of fun row col ↦ Fin.lastCases (motive := fun _ ↦ ℝ) (if col = 0 then -1 else 0)
    (fun idx ↦
      let ik := finProdFinEquiv.symm idx
      if col = 0 then -((P_Q.A *ᵥ (E_s.verts ik.2 - x).ofLp) ik.1)
      else -((P_Q.A *ᵥ (actionShiftDir R f s a x dir).ofLp) ik.1)) row
theorem actionShrinkDistLPMatrix_def (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) {a : A} (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    (E_s : HVPolytope d k_c k_v) (x : EuclideanSpace ℝ (Fin d)) (dir : Fin (d + 2)) :
    actionShrinkDistLPMatrix R f s hQ E_s x dir =
      let P_Q := simplexToHVPolytope (refActionAffineSimplex hQ)
      Matrix.of fun row col ↦ Fin.lastCases (motive := fun _ ↦ ℝ) (if col = 0 then -1 else 0)
        (fun idx ↦
          let ik := finProdFinEquiv.symm idx
          if col = 0 then -((P_Q.A *ᵥ (E_s.verts ik.2 - x).ofLp) ik.1)
          else -((P_Q.A *ᵥ (actionShiftDir R f s a x dir).ofLp) ik.1)) row := by rfl

/-- Right-hand side vector for the $(r, \ell)$ shrinking-and-shifting LP. -/
noncomputable def actionShrinkDistLPRHS (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) {a : A} (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    (k_v : ℕ) (r_max : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Fin ((d + 1) * k_v + 1) → ℝ :=
  let P_Q := simplexToHVPolytope (refActionAffineSimplex hQ)
  Fin.snoc (α := fun _ ↦ ℝ) (fun idx ↦
    let ik := finProdFinEquiv.symm idx; (P_Q.A *ᵥ x.ofLp) ik.1 - P_Q.b ik.1) (-r_max)
theorem actionShrinkDistLPRHS_def (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) {a : A} (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    (k_v : ℕ) (r_max : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    actionShrinkDistLPRHS R f s hQ k_v r_max x =
      let P_Q := simplexToHVPolytope (refActionAffineSimplex hQ)
      Fin.snoc (α := fun _ ↦ ℝ) (fun idx ↦
        let ik := finProdFinEquiv.symm idx
        (P_Q.A *ᵥ x.ofLp) ik.1 - P_Q.b ik.1) (-r_max) := by rfl

/-- Objective vector minimizing `-r` over `(r, ℓ) : Fin 2 → ℝ`. -/
def actionShrinkDistLPObj : Fin 2 → ℝ := ![-1, 0]
theorem actionShrinkDistLPObj_def : actionShrinkDistLPObj = ![-1, 0] := by rfl
theorem actionShrinkDistLPObj_dotProduct (z : Fin 2 → ℝ) :
    actionShrinkDistLPObj ⬝ᵥ z = -z 0 := by
  simp [actionShrinkDistLPObj, dotProduct, Fin.sum_univ_two]
private lemma actionShrinkDistLPMatrix_mulVec_castSucc (R : Fin (d + 1) → MarkovPolicy E)
    (f : EvalFn E d) (s : E.NonTerminal) {a : A}
    (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    (E_s : HVPolytope d k_c k_v) (x : EuclideanSpace ℝ (Fin d)) (dir : Fin (d + 2))
    (z : Fin 2 → ℝ) (i : Fin (d + 1)) (k : Fin k_v) :
    (actionShrinkDistLPMatrix R f s hQ E_s x dir *ᵥ z) (Fin.castSucc (finProdFinEquiv (i, k))) =
      -((simplexToHVPolytope (refActionAffineSimplex hQ)).A *ᵥ (E_s.verts k - x).ofLp) i * z 0 -
        ((simplexToHVPolytope (refActionAffineSimplex hQ)).A *ᵥ
          (actionShiftDir R f s a x dir).ofLp) i * z 1 := by
  simp only [actionShrinkDistLPMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Fin.lastCases_castSucc, Equiv.symm_apply_apply]; norm_num; ring
private lemma actionShrinkDistLPMatrix_mulVec_last (R : Fin (d + 1) → MarkovPolicy E)
    (f : EvalFn E d) (s : E.NonTerminal) {a : A}
    (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    (E_s : HVPolytope d k_c k_v) (x : EuclideanSpace ℝ (Fin d)) (dir : Fin (d + 2))
    (z : Fin 2 → ℝ) :
    (actionShrinkDistLPMatrix R f s hQ E_s x dir *ᵥ z) (Fin.last ((d + 1) * k_v)) = -z 0 := by
  simp [actionShrinkDistLPMatrix_def, Matrix.mulVec, dotProduct]
theorem isIneqPrimalFeasible_actionShrinkDistLP_iff (R : Fin (d + 1) → MarkovPolicy E)
    (f : EvalFn E d) (s : E.NonTerminal) {a : A}
    (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a)) (E_s : HVPolytope d k_c k_v)
    (r_max : ℝ) (x : EuclideanSpace ℝ (Fin d)) (dir : Fin (d + 2)) (z : Fin 2 → ℝ) :
    IsIneqPrimalFeasible (actionShrinkDistLPMatrix R f s hQ E_s x dir)
        (actionShrinkDistLPRHS R f s hQ k_v r_max x) z ↔
      z 0 ∈ Set.Icc (0 : ℝ) r_max ∧ 0 ≤ z 1 ∧
        {z 1 • actionShiftDir R f s a x dir + x} + z 0 • (E_s.vSet - {x}) ⊆
          refActionSimplex R f s a := by
  let P_Q := simplexToHVPolytope (refActionAffineSimplex hQ)
  rw [isIneqPrimalFeasible_iff, add_comm {z 1 • actionShiftDir R f s a x dir + x},
    ← refActionAffineSimplex_closedSimplex hQ, ← simplexToHVPolytope_vSet _,
    homothety_vSet_subset_vSet_iff E_s P_Q]
  refine ⟨fun ⟨hineq, hnn⟩ ↦ ?_, fun ⟨⟨hz0, hrmax⟩, hz1, hsub⟩ ↦ ⟨Fin.lastCases ?_ fun idx ↦ ?_,
    fun col ↦ by fin_cases col <;> assumption⟩⟩
  · have hl := hineq (Fin.last ((d + 1) * k_v))
    rw [actionShrinkDistLPMatrix_mulVec_last, actionShrinkDistLPRHS_def, Fin.snoc_last] at hl
    refine ⟨⟨hnn 0, by linarith⟩, hnn 1, fun i k ↦ ?_⟩
    have hi := hineq (Fin.castSucc (finProdFinEquiv (i, k)))
    rw [actionShrinkDistLPMatrix_mulVec_castSucc, actionShrinkDistLPRHS_def, Fin.snoc_castSucc,
      Equiv.symm_apply_apply] at hi
    rw [mulVec_ofLp_add_smul, mulVec_smul_add]; dsimp only [P_Q] at hi ⊢; linarith
  · rw [actionShrinkDistLPMatrix_mulVec_last, actionShrinkDistLPRHS_def, Fin.snoc_last]; linarith
  · obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective idx; have hik := hsub i k
    rw [mulVec_ofLp_add_smul, mulVec_smul_add] at hik
    rw [actionShrinkDistLPMatrix_mulVec_castSucc, actionShrinkDistLPRHS_def, Fin.snoc_castSucc,
      Equiv.symm_apply_apply]; dsimp only [P_Q] at hik ⊢; linarith
theorem isIneqPrimalOptimal_actionShrinkDistLP_iff (R : Fin (d + 1) → MarkovPolicy E)
    (f : EvalFn E d) (s : E.NonTerminal) {a : A}
    (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a)) (E_s : HVPolytope d k_c k_v)
    (r_max : ℝ) (x : EuclideanSpace ℝ (Fin d)) (dir : Fin (d + 2)) (z : Fin 2 → ℝ) :
    IsIneqPrimalOptimal (actionShrinkDistLPMatrix R f s hQ E_s x dir)
        (actionShrinkDistLPRHS R f s hQ k_v r_max x) actionShrinkDistLPObj z ↔
      z 0 ∈ Set.Icc (0 : ℝ) r_max ∧ 0 ≤ z 1 ∧
        {z 1 • actionShiftDir R f s a x dir + x} + z 0 • (E_s.vSet - {x}) ⊆
          refActionSimplex R f s a ∧
        ∀ r ∈ Set.Icc (0 : ℝ) r_max,
          (∃ ℓ ≥ (0 : ℝ), {ℓ • actionShiftDir R f s a x dir + x} + r • (E_s.vSet - {x}) ⊆
            refActionSimplex R f s a) → r ≤ z 0 := by
  rw [isIneqPrimalOptimal_neg_iff actionShrinkDistLPObj_dotProduct
    (isIneqPrimalFeasible_actionShrinkDistLP_iff R f s hQ E_s r_max x dir)]
  exact ⟨fun ⟨⟨hz0, hz1, hs⟩, hmax⟩ ↦ ⟨hz0, hz1, hs, fun r hr ⟨ℓ, hℓ, hsr⟩ ↦ by
      simpa using hmax ![r, ℓ] ⟨hr, hℓ, hsr⟩⟩,
    fun ⟨hz0, hz1, hs, hmax⟩ ↦ ⟨⟨hz0, hz1, hs⟩,
      fun z' ⟨hz'0, hz'1, hs'⟩ ↦ hmax (z' 0) hz'0 ⟨z' 1, hz'1, hs'⟩⟩⟩
theorem eq_actionShrinkFactor_of_isIneqPrimalOptimal (R : Fin (d + 1) → MarkovPolicy E)
    (f : EvalFn E d) (s : E.NonTerminal) {a : A}
    (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a)) (E_s : HVPolytope d k_c k_v)
    {r_max : ℝ} (hr_max : 0 ≤ r_max) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ E_s.vSet)
    {dir : Fin (d + 2)} (ha : a ∈ directionalActionSet R f s x dir) {z : Fin 2 → ℝ}
    (hopt : IsIneqPrimalOptimal (actionShrinkDistLPMatrix R f s hQ E_s x dir)
      (actionShrinkDistLPRHS R f s hQ k_v r_max x) actionShrinkDistLPObj z) :
    z 0 = actionShrinkFactor R f s r_max E_s.vSet x a dir :=
  let ⟨hz0, hz1, hsub, hmax⟩ :=
    (isIneqPrimalOptimal_actionShrinkDistLP_iff R f s hQ E_s r_max x dir z).mp hopt
  ((isGreatest_actionShrinkFactor R f s hr_max hx ha).unique
    ⟨⟨hz0, z 1, hz1, hsub⟩, fun r hr ↦ hmax r hr.1 hr.2⟩).symm
theorem exists_isIneqPrimalOptimal_actionShrinkDistLP (R : Fin (d + 1) → MarkovPolicy E)
    (f : EvalFn E d) (s : E.NonTerminal) {a : A}
    (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a)) (E_s : HVPolytope d k_c k_v)
    {r_max : ℝ} (hr_max : 0 ≤ r_max) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ E_s.vSet)
    {dir : Fin (d + 2)} (ha : a ∈ directionalActionSet R f s x dir) :
    ∃ z : Fin 2 → ℝ, IsIneqPrimalOptimal (actionShrinkDistLPMatrix R f s hQ E_s x dir)
      (actionShrinkDistLPRHS R f s hQ k_v r_max x) actionShrinkDistLPObj z :=
  let ⟨⟨hr0, ℓ, hℓ, hsub⟩, hmax⟩ := isGreatest_actionShrinkFactor R f s hr_max hx ha
  ⟨![actionShrinkFactor R f s r_max E_s.vSet x a dir, ℓ],
    (isIneqPrimalOptimal_actionShrinkDistLP_iff R f s hQ E_s r_max x dir _).mpr
      ⟨hr0, hℓ, hsub, fun _ hr ⟨ℓ', hℓ', hsub'⟩ ↦ hmax ⟨hr, ℓ', hℓ', hsub'⟩⟩⟩

/-- $((d + 1) k_v) \times 1$ constraint matrix for minimizing the shifting distance $\ell \ge 0$
at fixed shrinking factor `actionShrinkFactor`. -/
noncomputable def actionShiftLPMatrix (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) {a : A} (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    (k_v : ℕ) (x : EuclideanSpace ℝ (Fin d)) (dir : Fin (d + 2)) :
    Matrix (Fin ((d + 1) * k_v)) (Fin 1) ℝ :=
  Matrix.of fun idx _ ↦ -(((simplexToHVPolytope (refActionAffineSimplex hQ)).A *ᵥ
    (actionShiftDir R f s a x dir).ofLp) (finProdFinEquiv.symm idx).1)
theorem actionShiftLPMatrix_def (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) {a : A} (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    (k_v : ℕ) (x : EuclideanSpace ℝ (Fin d)) (dir : Fin (d + 2)) :
    actionShiftLPMatrix R f s hQ k_v x dir = Matrix.of fun idx _ ↦
      -(((simplexToHVPolytope (refActionAffineSimplex hQ)).A *ᵥ
        (actionShiftDir R f s a x dir).ofLp) (finProdFinEquiv.symm idx).1) := by rfl

/-- Right-hand side vector for the $\ell$-minimization LP at fixed `actionShrinkFactor`. -/
noncomputable def actionShiftLPRHS (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) {a : A} (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    (E_s : HVPolytope d k_c k_v) (r_max : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (dir : Fin (d + 2)) : Fin ((d + 1) * k_v) → ℝ :=
  let P_Q := simplexToHVPolytope (refActionAffineSimplex hQ)
  let r := actionShrinkFactor R f s r_max E_s.vSet x a dir
  fun idx ↦
    let ik := finProdFinEquiv.symm idx
    (P_Q.A *ᵥ (x + r • (E_s.verts ik.2 - x)).ofLp) ik.1 - P_Q.b ik.1
theorem actionShiftLPRHS_def (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) {a : A} (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    (E_s : HVPolytope d k_c k_v) (r_max : ℝ) (x : EuclideanSpace ℝ (Fin d)) (dir : Fin (d + 2)) :
    actionShiftLPRHS R f s hQ E_s r_max x dir =
      let P_Q := simplexToHVPolytope (refActionAffineSimplex hQ)
      let r := actionShrinkFactor R f s r_max E_s.vSet x a dir
      fun idx ↦
        let ik := finProdFinEquiv.symm idx
        (P_Q.A *ᵥ (x + r • (E_s.verts ik.2 - x)).ofLp) ik.1 - P_Q.b ik.1 := by rfl

/-- Objective vector minimizing `ℓ` over `ℓVec : Fin 1 → ℝ`. -/
def actionShiftLPObj : Fin 1 → ℝ := ![1]
theorem actionShiftLPObj_def : actionShiftLPObj = ![1] := by rfl
@[simp] theorem actionShiftLPObj_dotProduct (ℓVec : Fin 1 → ℝ) :
    actionShiftLPObj ⬝ᵥ ℓVec = ℓVec 0 := by simp [actionShiftLPObj, dotProduct]
private lemma actionShiftLPMatrix_mulVec (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) {a : A} (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a))
    (k_v : ℕ) (x : EuclideanSpace ℝ (Fin d)) (dir : Fin (d + 2)) (ℓVec : Fin 1 → ℝ)
    (i : Fin (d + 1)) (k : Fin k_v) :
    (actionShiftLPMatrix R f s hQ k_v x dir *ᵥ ℓVec) (finProdFinEquiv (i, k)) =
      -((simplexToHVPolytope (refActionAffineSimplex hQ)).A *ᵥ
        (actionShiftDir R f s a x dir).ofLp) i * ℓVec 0 := by
  simp only [actionShiftLPMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
    Matrix.of_apply, Equiv.symm_apply_apply]
theorem isIneqPrimalFeasible_actionShiftLP_iff (R : Fin (d + 1) → MarkovPolicy E)
    (f : EvalFn E d) (s : E.NonTerminal) {a : A}
    (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a)) (E_s : HVPolytope d k_c k_v)
    (r_max : ℝ) (x : EuclideanSpace ℝ (Fin d)) (dir : Fin (d + 2)) (ℓVec : Fin 1 → ℝ) :
    IsIneqPrimalFeasible (actionShiftLPMatrix R f s hQ k_v x dir)
        (actionShiftLPRHS R f s hQ E_s r_max x dir) ℓVec ↔
      0 ≤ ℓVec 0 ∧
        {ℓVec 0 • actionShiftDir R f s a x dir + x} +
          actionShrinkFactor R f s r_max E_s.vSet x a dir • (E_s.vSet - {x}) ⊆
            refActionSimplex R f s a := by
  let P_Q := simplexToHVPolytope (refActionAffineSimplex hQ)
  rw [isIneqPrimalFeasible_iff, and_comm, add_comm {ℓVec 0 • actionShiftDir R f s a x dir + x},
    ← refActionAffineSimplex_closedSimplex hQ, ← simplexToHVPolytope_vSet _,
    homothety_vSet_subset_vSet_iff E_s P_Q, forall_finProd_eq_iff (m := d + 1) (n := k_v),
    forall_fin1_iff]
  refine and_congr Iff.rfl (forall₂_congr fun i k ↦ ?_)
  rw [actionShiftLPMatrix_mulVec, actionShiftLPRHS_def]
  simp only [Equiv.symm_apply_apply, mulVec_add_smul, mulVec_ofLp_add_smul, mulVec_smul_add]
  dsimp only [P_Q]; constructor <;> intro h <;> linarith
theorem isIneqPrimalOptimal_actionShiftLP_iff (R : Fin (d + 1) → MarkovPolicy E)
    (f : EvalFn E d) (s : E.NonTerminal) {a : A}
    (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a)) (E_s : HVPolytope d k_c k_v)
    (r_max : ℝ) (x : EuclideanSpace ℝ (Fin d)) (dir : Fin (d + 2)) (ℓVec : Fin 1 → ℝ) :
    IsIneqPrimalOptimal (actionShiftLPMatrix R f s hQ k_v x dir)
        (actionShiftLPRHS R f s hQ E_s r_max x dir) actionShiftLPObj ℓVec ↔
      IsLeast {ℓ : ℝ | 0 ≤ ℓ ∧ {ℓ • actionShiftDir R f s a x dir + x} +
        actionShrinkFactor R f s r_max E_s.vSet x a dir • (E_s.vSet - {x}) ⊆
          refActionSimplex R f s a} (ℓVec 0) := by
  rw [isIneqPrimalOptimal_pos_iff actionShiftLPObj_dotProduct
    (isIneqPrimalFeasible_actionShiftLP_iff R f s hQ E_s r_max x dir)]
  exact ⟨fun ⟨h, hlb⟩ ↦ ⟨h, fun ℓ hℓ ↦ hlb (fun _ ↦ ℓ) hℓ⟩,
    fun ⟨h, hlb⟩ ↦ ⟨h, fun _ hℓ' ↦ hlb hℓ'⟩⟩
theorem eq_actionShiftDist_of_isIneqPrimalOptimal (R : Fin (d + 1) → MarkovPolicy E)
    (f : EvalFn E d) (s : E.NonTerminal) {a : A}
    (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a)) (E_s : HVPolytope d k_c k_v)
    {r_max : ℝ} (hr_max : 0 ≤ r_max) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ E_s.vSet)
    {dir : Fin (d + 2)} (ha : a ∈ directionalActionSet R f s x dir) {ℓVec : Fin 1 → ℝ}
    (hopt : IsIneqPrimalOptimal (actionShiftLPMatrix R f s hQ k_v x dir)
      (actionShiftLPRHS R f s hQ E_s r_max x dir) actionShiftLPObj ℓVec) :
    ℓVec 0 = actionShiftDist R f s r_max E_s.vSet x a dir :=
  ((isIneqPrimalOptimal_actionShiftLP_iff R f s hQ E_s r_max x dir ℓVec).mp hopt).unique
    (isLeast_actionShiftDist R f s hr_max hx ha)
theorem exists_isIneqPrimalOptimal_actionShiftLP (R : Fin (d + 1) → MarkovPolicy E)
    (f : EvalFn E d) (s : E.NonTerminal) {a : A}
    (hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R i) f s a)) (E_s : HVPolytope d k_c k_v)
    {r_max : ℝ} (hr_max : 0 ≤ r_max) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ E_s.vSet)
    {dir : Fin (d + 2)} (ha : a ∈ directionalActionSet R f s x dir) :
    ∃ ℓVec : Fin 1 → ℝ, IsIneqPrimalOptimal (actionShiftLPMatrix R f s hQ k_v x dir)
      (actionShiftLPRHS R f s hQ E_s r_max x dir) actionShiftLPObj ℓVec :=
  ⟨fun _ ↦ actionShiftDist R f s r_max E_s.vSet x a dir,
    (isIneqPrimalOptimal_actionShiftLP_iff R f s hQ E_s r_max x dir _).mpr
      (isLeast_actionShiftDist R f s hr_max hx ha)⟩
end ActionShrinkDistLPs

/-! ### Homothetic Minkowski Sum Identity and Candidate Mixture LP (`Fin (d + 4 + k_v * k_c)`) -/

section MixtureLP
private lemma smul_convex_add_smul_convex {V : Type*} [AddCommGroup V] [Module ℝ V]
    {C : Set V} (hconv : Convex ℝ C) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    α • C + β • C = (α + β) • C := by
  ext z; rw [mem_add, mem_smul_set]; constructor
  · rintro ⟨_, ⟨c₁, hc₁, rfl⟩, _, ⟨c₂, hc₂, rfl⟩, rfl⟩
    rcases (add_nonneg hα hβ).eq_or_lt with h0 | hpos
    · exact ⟨c₁, hc₁, by simp [show α = 0 by linarith, show β = 0 by linarith]⟩
    · refine ⟨(α / (α + β)) • c₁ + (β / (α + β)) • c₂, hconv hc₁ hc₂ (div_nonneg hα hpos.le)
        (div_nonneg hβ hpos.le) (by rw [← add_div, div_self hpos.ne']), ?_⟩
      dsimp only; rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne',
        mul_div_cancel₀ _ hpos.ne']
  · rintro ⟨c, hc, rfl⟩
    exact ⟨α • c, smul_mem_smul_set hc, β • c, smul_mem_smul_set hc, (add_smul α β c).symm⟩
private lemma smul_singleton_add_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (p r : ℝ) (w : V) (C : Set V) : p • ({w} + r • C) = {p • w} + (p * r) • C := by
  ext z; simp only [mem_smul_set, mem_add, mem_singleton_iff]; constructor
  · rintro ⟨_, ⟨_, hw, _, ⟨c, hc, rfl⟩, rfl⟩, rfl⟩
    exact ⟨p • w, rfl, (p * r) • c, ⟨c, hc, rfl⟩, by rw [hw, smul_add, smul_smul]⟩
  · rintro ⟨_, hw, _, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨w + r • c, ⟨w, rfl, r • c, ⟨c, hc, rfl⟩, rfl⟩, by rw [hw, smul_add, smul_smul]⟩
private lemma sum_singleton_add_smul_finset {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    {C : Set V} (hconv : Convex ℝ C) (hne : C.Nonempty) (t : Finset ι) (a : ι → V)
    {α : ι → ℝ} (hα : ∀ i, 0 ≤ α i) :
    ∑ i ∈ t, ({a i} + α i • C) = {∑ i ∈ t, a i} + (∑ i ∈ t, α i) • C := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    ext z; simp only [Finset.sum_empty, singleton_zero, zero_add, mem_smul_set, zero_smul]
    exact ⟨fun hz ↦ let ⟨c, hc⟩ := hne; ⟨c, hc, hz.symm⟩, fun ⟨_, _, hz⟩ ↦ hz.symm⟩
  | insert i s his ih =>
    rw [Finset.sum_insert his, Finset.sum_insert his, Finset.sum_insert his, ih, add_assoc,
      ← add_assoc (α i • C), add_comm (α i • C) {∑ j ∈ s, a j}, add_assoc, ← add_assoc {a i},
      singleton_add_singleton, smul_convex_add_smul_convex hconv (hα i)
        (Finset.sum_nonneg fun j _ ↦ hα j)]

/-- Exact homothetic Minkowski sum identity for nonnegative weights and any nonempty convex
set. -/
theorem sum_smul_singleton_add_smul_eq {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    {C : Set V} (hconv : Convex ℝ C) (hne : C.Nonempty) {p r : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hr : ∀ i, 0 ≤ r i) (w : ι → V) :
    ∑ i : ι, p i • ({w i} + r i • C) = {∑ i : ι, p i • w i} + (∑ i : ι, p i * r i) • C := by
  simp_rw [smul_singleton_add_smul]
  exact sum_singleton_add_smul_finset hconv hne Finset.univ (fun i ↦ p i • w i)
    fun i ↦ mul_nonneg (hp i) (hr i)

/-- Row equivalence indexing the $d + 4 + k_v k_c$ constraints of the candidate mixture LP. -/
def mixRowEquiv (d k_c k_v : ℕ) :
    (Fin (d + 2) ⊕ Fin 2) ⊕ (Fin k_v × Fin k_c) ≃ Fin (d + 4 + k_v * k_c) :=
  ((finSumFinEquiv (m := d + 2) (n := 2)).sumCongr
    (finProdFinEquiv (m := k_v) (n := k_c))).trans finSumFinEquiv
theorem mixRowEquiv_def (d k_c k_v : ℕ) :
    mixRowEquiv d k_c k_v = ((finSumFinEquiv (m := d + 2) (n := 2)).sumCongr
      (finProdFinEquiv (m := k_v) (n := k_c))).trans finSumFinEquiv := by rfl

/-- $(d + 4 + k_v k_c) \times (d + 2)$ constraint matrix for the $p_0$-maximizing candidate
mixture LP over $\Delta(\mathrm{Fin}(d + 2))$. -/
noncomputable def candidateMixtureMatrix {d k_c k_v : ℕ} (E_s : HVPolytope d k_c k_v)
    (x : EuclideanSpace ℝ (Fin d)) (w : Fin (d + 2) → EuclideanSpace ℝ (Fin d))
    (r : Fin (d + 2) → ℝ) : Matrix (Fin (d + 4 + k_v * k_c)) (Fin (d + 2)) ℝ :=
  Matrix.of fun row i ↦ match (mixRowEquiv d k_c k_v).symm row with
    | Sum.inl (Sum.inl i₀) => if i = i₀ then 1 else 0
    | Sum.inl (Sum.inr j) => if j = 0 then 1 else -1
    | Sum.inr (k, c) => -((E_s.A *ᵥ (w i + r i • (E_s.verts k - x)).ofLp) c)
theorem candidateMixtureMatrix_def {d k_c k_v : ℕ} (E_s : HVPolytope d k_c k_v)
    (x : EuclideanSpace ℝ (Fin d)) (w : Fin (d + 2) → EuclideanSpace ℝ (Fin d))
    (r : Fin (d + 2) → ℝ) : candidateMixtureMatrix E_s x w r = Matrix.of fun row i ↦
      match (mixRowEquiv d k_c k_v).symm row with
      | Sum.inl (Sum.inl i₀) => if i = i₀ then 1 else 0
      | Sum.inl (Sum.inr j) => if j = 0 then 1 else -1
      | Sum.inr (k, c) => -((E_s.A *ᵥ (w i + r i • (E_s.verts k - x)).ofLp) c) := by rfl

/-- Right-hand side vector for the candidate mixture LP. -/
noncomputable def candidateMixtureRHS {d k_c k_v : ℕ} (E_s : HVPolytope d k_c k_v) :
    Fin (d + 4 + k_v * k_c) → ℝ :=
  fun row ↦ match (mixRowEquiv d k_c k_v).symm row with
    | Sum.inl (Sum.inl _) => 0
    | Sum.inl (Sum.inr j) => if j = 0 then 1 else -1
    | Sum.inr (_, c) => -(E_s.b c)
theorem candidateMixtureRHS_def {d k_c k_v : ℕ} (E_s : HVPolytope d k_c k_v) :
    candidateMixtureRHS E_s = fun row ↦ match (mixRowEquiv d k_c k_v).symm row with
      | Sum.inl (Sum.inl _) => 0
      | Sum.inl (Sum.inr j) => if j = 0 then 1 else -1
      | Sum.inr (_, c) => -(E_s.b c) := by rfl

/-- Objective vector minimizing `-p 0` over candidate weights `p : Fin (d + 2) → ℝ`. -/
def candidateMixtureObj (d : ℕ) : Fin (d + 2) → ℝ := fun i ↦ if i = 0 then -1 else 0
theorem candidateMixtureObj_def (d : ℕ) :
    candidateMixtureObj d = fun i : Fin (d + 2) ↦ if i = 0 then (-1 : ℝ) else 0 := by rfl
@[simp] theorem candidateMixtureObj_dotProduct {d : ℕ} (p : Fin (d + 2) → ℝ) :
    candidateMixtureObj d ⬝ᵥ p = -p 0 := by simp [candidateMixtureObj, dotProduct]
private lemma sum_mul_mulVec_eq {d k_c : ℕ} (A : Matrix (Fin k_c) (Fin d) ℝ)
    (w : Fin (d + 2) → EuclideanSpace ℝ (Fin d)) (r : Fin (d + 2) → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (p : Fin (d + 2) → ℝ) (c : Fin k_c) :
    ∑ i : Fin (d + 2), p i * (A *ᵥ (w i + r i • v).ofLp) c =
      (A *ᵥ ((∑ i : Fin (d + 2), p i • w i).ofLp +
        (∑ i : Fin (d + 2), p i * r i) • v.ofLp)) c := by
  simp_rw [show ∀ i, p i * (A *ᵥ (w i + r i • v).ofLp) c =
      (A *ᵥ (p i • (w i + r i • v)).ofLp) c from fun i ↦ by
    rw [WithLp.ofLp_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]]
  rw [show ∑ i : Fin (d + 2), (A *ᵥ (p i • (w i + r i • v)).ofLp) c =
      (A *ᵥ (∑ i : Fin (d + 2), p i • (w i + r i • v)).ofLp) c by
    simp only [Matrix.mulVec, dotProduct, WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm], ← WithLp.ofLp_smul, ← WithLp.ofLp_add]
  congr 2; apply WithLp.ofLp_injective 2; ext j
  simp only [smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul]
private lemma candidateMixtureMatrix_mulVec_inr {d k_c k_v : ℕ} (E_s : HVPolytope d k_c k_v)
    (x : EuclideanSpace ℝ (Fin d)) (w : Fin (d + 2) → EuclideanSpace ℝ (Fin d))
    (r : Fin (d + 2) → ℝ) (p : Fin (d + 2) → ℝ) (k : Fin k_v) (c : Fin k_c) :
    (candidateMixtureMatrix E_s x w r *ᵥ p) (mixRowEquiv d k_c k_v (Sum.inr (k, c))) =
      -(∑ i : Fin (d + 2), p i * (E_s.A *ᵥ (w i + r i • (E_s.verts k - x)).ofLp) c) := by
  simp only [candidateMixtureMatrix_def, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Equiv.symm_apply_apply, neg_mul, Finset.sum_neg_distrib]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
private lemma candidateMixtureRHS_inr {d k_c k_v : ℕ} (E_s : HVPolytope d k_c k_v)
    (k : Fin k_v) (c : Fin k_c) :
    candidateMixtureRHS E_s (mixRowEquiv d k_c k_v (Sum.inr (k, c))) = -(E_s.b c) := by
  rw [candidateMixtureRHS_def]; dsimp only; rw [Equiv.symm_apply_apply]
theorem isIneqPrimalFeasible_candidateMixture_iff {d k_c k_v : ℕ} (E_s : HVPolytope d k_c k_v)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ E_s.vSet)
    (w : Fin (d + 2) → EuclideanSpace ℝ (Fin d)) {r : Fin (d + 2) → ℝ} (hr : ∀ i, 0 ≤ r i)
    (p : Fin (d + 2) → ℝ) :
    IsIneqPrimalFeasible (candidateMixtureMatrix E_s x w r) (candidateMixtureRHS E_s) p ↔
      (∀ i, 0 ≤ p i) ∧ (∑ i : Fin (d + 2), p i = 1) ∧
        ∑ i : Fin (d + 2), p i • ({w i} + r i • (E_s.vSet - {x})) ⊆ E_s.vSet := by
  have hC_conv : Convex ℝ (E_s.vSet - {x}) := E_s.convex_vSet.sub (convex_singleton x)
  have hC_ne : (E_s.vSet - {x}).Nonempty := ⟨0, ⟨x, hx, x, rfl, sub_self x⟩⟩
  rw [isIneqPrimalFeasible_iff]; constructor
  · rintro ⟨hineq, hnn⟩
    have hlo := hineq (mixRowEquiv d k_c k_v (Sum.inl (Sum.inr 0)))
    have hhi := hineq (mixRowEquiv d k_c k_v (Sum.inl (Sum.inr 1)))
    simp only [candidateMixtureMatrix_def, candidateMixtureRHS_def, Matrix.mulVec, dotProduct,
      Matrix.of_apply, Equiv.symm_apply_apply] at hlo hhi; norm_num at hlo hhi
    refine ⟨hnn, by linarith, ?_⟩
    rw [sum_smul_singleton_add_smul_eq hC_conv hC_ne hnn hr, add_comm,
      homothety_vSet_subset_vSet_iff E_s E_s]
    intro c k; have hkc := hineq (mixRowEquiv d k_c k_v (Sum.inr (k, c)))
    rw [candidateMixtureMatrix_mulVec_inr, candidateMixtureRHS_inr, sum_mul_mulVec_eq] at hkc
    linarith
  · rintro ⟨hnn, hsum1, hsub⟩
    rw [sum_smul_singleton_add_smul_eq hC_conv hC_ne hnn hr, add_comm,
      homothety_vSet_subset_vSet_iff E_s E_s] at hsub
    refine ⟨fun row ↦ ?_, hnn⟩
    obtain ⟨(i₀ | j) | ⟨k, c⟩, rfl⟩ := (mixRowEquiv d k_c k_v).surjective row
    · simp only [candidateMixtureMatrix_def, candidateMixtureRHS_def, Matrix.mulVec, dotProduct,
        Matrix.of_apply, Equiv.symm_apply_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]; exact hnn i₀
    · fin_cases j <;> simp only [candidateMixtureMatrix_def, candidateMixtureRHS_def,
        Matrix.mulVec, dotProduct, Matrix.of_apply, Equiv.symm_apply_apply] <;>
        norm_num <;> linarith
    · have hkc := hsub c k; rw [← sum_mul_mulVec_eq] at hkc
      rw [candidateMixtureMatrix_mulVec_inr, candidateMixtureRHS_inr]; linarith
private lemma pmf_sum_toReal {α : Type*} [Fintype α] (p : PMF α) :
    ∑ i : α, (p i).toReal = 1 := by
  have htr := (ENNReal.toReal_sum (s := Finset.univ) fun i _ ↦ p.apply_ne_top i).symm
  rwa [show ∑ i : α, p i = 1 by simpa [tsum_fintype] using p.tsum_coe, ENNReal.toReal_one] at htr
theorem isIneqPrimalOptimal_candidateMixture_pmf_iff {S A : Type*} {E : Environment S A}
    {d k_c k_v : ℕ} [Finite S] (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) {r_max : ℝ} (hr_max : 0 ≤ r_max) (E_s : HVPolytope d k_c k_v)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ E_s.vSet)
    (cand : (i : Fin (d + 2)) → {a : A // a ∈ directionalActionSet R f s x i})
    (p : PMF (Fin (d + 2))) :
    let w : Fin (d + 2) → EuclideanSpace ℝ (Fin d) := fun i ↦
      actionShiftDist R f s r_max E_s.vSet x (cand i).1 i •
        actionShiftDir R f s (cand i).1 x i + x
    let r : Fin (d + 2) → ℝ := fun i ↦ actionShrinkFactor R f s r_max E_s.vSet x (cand i).1 i
    let E_cand : Fin (d + 2) → Set (EuclideanSpace ℝ (Fin d)) := fun i ↦
      shrinkActionAspiration R f s r_max E_s.vSet x (cand i).1 i
    IsIneqPrimalOptimal (candidateMixtureMatrix E_s x w r)
        (candidateMixtureRHS E_s) (candidateMixtureObj d) (fun i ↦ (p i).toReal) ↔
      pmfSetExpect p E_cand ⊆ E_s.vSet ∧
        ∀ q : PMF (Fin (d + 2)), pmfSetExpect q E_cand ⊆ E_s.vSet →
          (q 0).toReal ≤ (p 0).toReal := by
  intro w r E_cand
  have hr : ∀ i, 0 ≤ r i :=
    fun i ↦ (isGreatest_actionShrinkFactor R f s hr_max hx (cand i).2).1.1.1
  have hEc_eq : ∀ i, E_cand i = {w i} + r i • (E_s.vSet - {x}) :=
    fun i ↦ shrinkActionAspiration_def R f s r_max E_s.vSet x (cand i).1 i
  have hne : ∀ i, (E_cand i).Nonempty :=
    fun i ↦ shrinkActionAspiration_nonempty R f s r_max hx (cand i).1 i
  rw [isIneqPrimalOptimal_neg_iff candidateMixtureObj_dotProduct
    (isIneqPrimalFeasible_candidateMixture_iff E_s hx w hr)]
  simp_rw [← hEc_eq, ← pmfSetExpect_eq_sum_smul p hne]
  refine ⟨fun ⟨⟨_, _, hsub⟩, hmax⟩ ↦ ⟨hsub, fun q hq ↦ hmax _ ⟨fun _ ↦ ENNReal.toReal_nonneg,
      pmf_sum_toReal q, by rw [← pmfSetExpect_eq_sum_smul q hne]; exact hq⟩⟩,
    fun ⟨hsub, hmax⟩ ↦ ⟨⟨fun _ ↦ ENNReal.toReal_nonneg, pmf_sum_toReal p, hsub⟩,
      fun p' ⟨hnn, hsum, hp'⟩ ↦ ?_⟩⟩
  let q : PMF (Fin (d + 2)) := PMF.ofFintype (fun i ↦ ENNReal.ofReal (p' i))
    (by rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hnn i, hsum, ENNReal.ofReal_one])
  have hq_tr : ∀ i, (q i).toReal = p' i := fun i ↦ by simp [q, ENNReal.toReal_ofReal (hnn i)]
  simpa [hq_tr 0] using hmax q (by
    rw [pmfSetExpect_eq_sum_smul q hne]; simpa [hq_tr, hEc_eq] using hp')
theorem exists_isIneqPrimalOptimal_candidateMixture {S A : Type*} {E : Environment S A}
    {d k_c k_v : ℕ} [Finite S] (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) {r_max : ℝ} (hr0 : 0 ≤ r_max) (hr1 : r_max ≤ 1)
    (E_s : HVPolytope d k_c k_v) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ E_s.vSet)
    (hsub : E_s.vSet ⊆ refStateSimplex R f s.1)
    (cand : (i : Fin (d + 2)) → {a : A // a ∈ directionalActionSet R f s x i}) :
    let w : Fin (d + 2) → EuclideanSpace ℝ (Fin d) := fun i ↦
      actionShiftDist R f s r_max E_s.vSet x (cand i).1 i •
        actionShiftDir R f s (cand i).1 x i + x
    let r : Fin (d + 2) → ℝ := fun i ↦ actionShrinkFactor R f s r_max E_s.vSet x (cand i).1 i
    ∃ p_opt : PMF (Fin (d + 2)),
      IsIneqPrimalOptimal (candidateMixtureMatrix E_s x w r)
        (candidateMixtureRHS E_s) (candidateMixtureObj d) (fun i ↦ (p_opt i).toReal) :=
  let ⟨p_opt, hpsub, hpmax⟩ := exists_optimal_candidate_mixture_pmf R f s hr0 hr1
    E_s.convex_vSet E_s.isCompact_vSet hx hsub cand
  ⟨p_opt, (isIneqPrimalOptimal_candidateMixture_pmf_iff R f s hr0 E_s hx cand p_opt).mpr
    ⟨hpsub, hpmax⟩⟩
end MixtureLP

/-! ### Vaidya LP Complexity Functions and `Asymptotics.IsBigO` Bounds (Propositions 1–2) -/

section VaidyaBounds
/-- Vaidya linear-program factor $f(m, n) = (m + n)^{3/2} n$ for an LP with $m$ constraints
and $n$ variables. -/
noncomputable def vaidyaF (m n : ℕ) : ℝ := ((m + n : ℝ) ^ (3 / 2 : ℝ)) * (n : ℝ)
theorem vaidyaF_def (m n : ℕ) : vaidyaF m n = ((m + n : ℝ) ^ (3 / 2 : ℝ)) * (n : ℝ) := by rfl
theorem vaidyaF_nonneg (m n : ℕ) : 0 ≤ vaidyaF m n :=
  mul_nonneg (Real.rpow_nonneg (by positivity) _) (Nat.cast_nonneg n)
/-- Total time cost for shrinking action-to-state propagation from verified LP and linear-system
dimensions. -/
noncomputable def prop1TotalCost (d k_c k_v : ℕ) (L ω : ℝ) : ℝ :=
  vaidyaF (k_c + 1) (d + 1) * L + (d + 1 : ℝ) ^ ω +
    vaidyaF ((d + 1) * k_v + 1) 1 * L + (d : ℝ) * (k_c + k_v)
theorem prop1TotalCost_def (d k_c k_v : ℕ) (L ω : ℝ) :
    prop1TotalCost d k_c k_v L ω = vaidyaF (k_c + 1) (d + 1) * L + (d + 1 : ℝ) ^ ω +
      vaidyaF ((d + 1) * k_v + 1) 1 * L + (d : ℝ) * (k_c + k_v) := by rfl
theorem prop1TotalCost_nonneg {d k_c k_v : ℕ} {L : ℝ} (hL : 0 ≤ L) (ω : ℝ) :
    0 ≤ prop1TotalCost d k_c k_v L ω := by
  rw [prop1TotalCost_def]; have := vaidyaF_nonneg (k_c + 1) (d + 1)
  have := vaidyaF_nonneg ((d + 1) * k_v + 1) 1; positivity
/-- Total time cost for shrinking action selection from verified LP dimensions. -/
noncomputable def prop2TotalCost (d k_c k_v cardA : ℕ) (L : ℝ) : ℝ :=
  vaidyaF (k_c + 1) (d + 1) * L + ((d + 1) * cardA : ℝ) * vaidyaF (d + 2) 1 * L +
    ((d + 2) * cardA : ℝ) * (vaidyaF ((d + 1) * k_v + 1) 2 + vaidyaF ((d + 1) * k_v) 1) * L +
    vaidyaF (d + 4 + k_v * k_c) (d + 2) * L + (d : ℝ) * (k_c + k_v) * (d + 2)
theorem prop2TotalCost_def (d k_c k_v cardA : ℕ) (L : ℝ) :
    prop2TotalCost d k_c k_v cardA L =
      vaidyaF (k_c + 1) (d + 1) * L + ((d + 1) * cardA : ℝ) * vaidyaF (d + 2) 1 * L +
        ((d + 2) * cardA : ℝ) * (vaidyaF ((d + 1) * k_v + 1) 2 + vaidyaF ((d + 1) * k_v) 1) * L +
        vaidyaF (d + 4 + k_v * k_c) (d + 2) * L + (d : ℝ) * (k_c + k_v) * (d + 2) := by rfl
theorem prop2TotalCost_nonneg {d k_c k_v cardA : ℕ} {L : ℝ} (hL : 0 ≤ L) :
    0 ≤ prop2TotalCost d k_c k_v cardA L := by
  rw [prop2TotalCost_def]
  have := vaidyaF_nonneg (k_c + 1) (d + 1); have := vaidyaF_nonneg (d + 2) 1
  have := vaidyaF_nonneg ((d + 1) * k_v + 1) 2; have := vaidyaF_nonneg ((d + 1) * k_v) 1
  have := vaidyaF_nonneg (d + 4 + k_v * k_c) (d + 2); positivity
/-- Parameter domain for the general action-to-state complexity bound. -/
def prop1Domain : Set (ℕ × ℕ × ℕ × ℝ × ℝ) :=
  {p | 1 ≤ p.1 ∧ p.1 + 1 ≤ p.2.1 ∧ p.1 + 1 ≤ p.2.2.1 ∧
    1 ≤ p.2.2.2.1 ∧ 2 ≤ p.2.2.2.2 ∧ p.2.2.2.2 ≤ 5 / 2}
theorem prop1Domain_def : prop1Domain = {p : ℕ × ℕ × ℕ × ℝ × ℝ | 1 ≤ p.1 ∧ p.1 + 1 ≤ p.2.1 ∧
    p.1 + 1 ≤ p.2.2.1 ∧ 1 ≤ p.2.2.2.1 ∧ 2 ≤ p.2.2.2.2 ∧ p.2.2.2.2 ≤ 5 / 2} := by rfl
theorem mem_prop1Domain_iff {p : ℕ × ℕ × ℕ × ℝ × ℝ} : p ∈ prop1Domain ↔ 1 ≤ p.1 ∧ p.1 + 1 ≤
    p.2.1 ∧ p.1 + 1 ≤ p.2.2.1 ∧ 1 ≤ p.2.2.2.1 ∧ 2 ≤ p.2.2.2.2 ∧ p.2.2.2.2 ≤ 5 / 2 := by rfl
theorem prop1Domain_nonempty : prop1Domain.Nonempty :=
  ⟨(2, 3, 3, 1, 5 / 2), by rw [mem_prop1Domain_iff]; norm_num⟩
/-- Parameter domain for the simplex specialization of action-to-state propagation. -/
def prop1SimplexDomain : Set (ℕ × ℝ × ℝ) := {p | 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 2 ≤ p.2.2 ∧ p.2.2 ≤ 5 / 2}
theorem prop1SimplexDomain_def : prop1SimplexDomain =
    {p : ℕ × ℝ × ℝ | 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 2 ≤ p.2.2 ∧ p.2.2 ≤ 5 / 2} := by rfl
theorem mem_prop1SimplexDomain_iff {p : ℕ × ℝ × ℝ} : p ∈ prop1SimplexDomain ↔
    1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 2 ≤ p.2.2 ∧ p.2.2 ≤ 5 / 2 := prop1SimplexDomain_def ▸ Iff.rfl
theorem prop1SimplexDomain_nonempty : prop1SimplexDomain.Nonempty :=
  ⟨(2, 1, 5 / 2), by rw [mem_prop1SimplexDomain_iff]; norm_num⟩
/-- Parameter domain for the general action-selection complexity bound. -/
def prop2Domain : Set (ℕ × ℕ × ℕ × ℕ × ℝ) :=
  {p | 1 ≤ p.1 ∧ p.1 + 1 ≤ p.2.1 ∧ p.1 + 1 ≤ p.2.2.1 ∧ 1 ≤ p.2.2.2.1 ∧ 1 ≤ p.2.2.2.2}
theorem prop2Domain_def : prop2Domain = {p : ℕ × ℕ × ℕ × ℕ × ℝ |
    1 ≤ p.1 ∧ p.1 + 1 ≤ p.2.1 ∧ p.1 + 1 ≤ p.2.2.1 ∧ 1 ≤ p.2.2.2.1 ∧ 1 ≤ p.2.2.2.2} := by rfl
theorem mem_prop2Domain_iff {p : ℕ × ℕ × ℕ × ℕ × ℝ} : p ∈ prop2Domain ↔ 1 ≤ p.1 ∧
    p.1 + 1 ≤ p.2.1 ∧ p.1 + 1 ≤ p.2.2.1 ∧ 1 ≤ p.2.2.2.1 ∧ 1 ≤ p.2.2.2.2 := by rfl
theorem prop2Domain_nonempty : prop2Domain.Nonempty :=
  ⟨(2, 3, 3, 2, 1), by rw [mem_prop2Domain_iff]; norm_num⟩
/-- Parameter domain for the simplex specialization of action selection. -/
def prop2SimplexDomain : Set (ℕ × ℕ × ℝ) := {p | 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2}
theorem prop2SimplexDomain_def :
    prop2SimplexDomain = {p : ℕ × ℕ × ℝ | 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2} := by rfl
theorem mem_prop2SimplexDomain_iff {p : ℕ × ℕ × ℝ} :
    p ∈ prop2SimplexDomain ↔ 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2 := prop2SimplexDomain_def ▸ Iff.rfl
theorem prop2SimplexDomain_nonempty : prop2SimplexDomain.Nonempty :=
  ⟨(2, 2, 1), by rw [mem_prop2SimplexDomain_iff]; norm_num⟩
private lemma rpow_three_halves_mul_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ 4 * y) (hy : 0 ≤ y) :
    x ^ (3 / 2 : ℝ) ≤ 8 * y ^ (3 / 2 : ℝ) :=
  (Real.rpow_le_rpow hx hxy (by norm_num)).trans_eq (by
    rw [Real.mul_rpow (by norm_num) hy, show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]; norm_num)
private lemma rpow_three_halves_two_mul_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ 2 * y) (hy : 0 ≤ y) :
    x ^ (3 / 2 : ℝ) ≤ 4 * y ^ (3 / 2 : ℝ) :=
  ((Real.rpow_le_rpow hx hxy (by norm_num)).trans_eq (Real.mul_rpow (by norm_num) hy)).trans
    (mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by norm_num : (3 / 2 : ℝ) ≤ 2)).trans_eq (by norm_num)) (Real.rpow_nonneg hy _))
private lemma vaidyaF_mul_le (m n : ℕ) {a b : ℝ} (ha : 0 ≤ a)
    (hm : (m : ℝ) + n ≤ 4 * a) (hn : (n : ℝ) ≤ b) :
    vaidyaF m n ≤ (8 * b) * a ^ (3 / 2 : ℝ) :=
  vaidyaF_def m n ▸ (mul_le_mul (rpow_three_halves_mul_le (by positivity) hm ha) hn
    (Nat.cast_nonneg n) (by positivity)).trans_eq (by ring)
private lemma vaidyaF_dkv_le (m n d k_v : ℕ) (b : ℝ)
    (hm : (m : ℝ) + n ≤ 4 * ((d : ℝ) * k_v)) (hn : (n : ℝ) ≤ b) :
    vaidyaF m n ≤ (8 * b) * ((d : ℝ) ^ (3 / 2 : ℝ) * (k_v : ℝ) ^ (3 / 2 : ℝ)) :=
  (vaidyaF_mul_le m n (by positivity) hm hn).trans_eq
    (by rw [Real.mul_rpow (by positivity) (by positivity)])
private lemma x_le_rpow_three_halves {x : ℝ} (hx : 1 ≤ x) : x ≤ x ^ (3 / 2 : ℝ) :=
  (Real.rpow_one x).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hx (by norm_num))
private lemma sq_rpow_three_halves {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (2 : ℕ)) ^ (3 / 2 : ℝ) = x ^ (3 : ℕ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
private lemma isBigO_principal_of_nonneg_le {α : Type*} {s : Set α} {f g : α → ℝ} (c : ℝ)
    (hf : ∀ p ∈ s, 0 ≤ f p) (hg : ∀ p ∈ s, 0 ≤ g p) (hle : ∀ p ∈ s, f p ≤ c * g p) :
    f =O[Filter.principal s] g :=
  Asymptotics.IsBigO.of_bound c (Filter.eventually_principal.mpr fun p hp ↦ by
    rw [Real.norm_of_nonneg (hf p hp), Real.norm_of_nonneg (hg p hp)]; exact hle p hp)
private lemma vaidyaF_mul_L_le (m n : ℕ) (a b : ℝ) {L : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L)
    (hm : (m : ℝ) + n ≤ 4 * a) (hn : (n : ℝ) ≤ b) :
    vaidyaF m n * L ≤ (8 * b) * a ^ (3 / 2 : ℝ) * L :=
  (mul_le_mul_of_nonneg_right (vaidyaF_mul_le m n ha hm hn) hL).trans_eq (by ring)
theorem prop1TotalCost_le {p : ℕ × ℕ × ℕ × ℝ × ℝ} (hp : p ∈ prop1Domain) :
    prop1TotalCost p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 ≤
      19 * (((p.2.1 : ℝ) ^ (3 / 2 : ℝ) * (p.1 : ℝ) +
        ((p.1 : ℝ) * (p.2.2.1 : ℝ)) ^ (3 / 2 : ℝ)) * p.2.2.2.1) := by
  obtain ⟨hd_nat, hkc_nat, hkv_nat, hL, -, hω_hi⟩ := mem_prop1Domain_iff.mp hp
  set d := p.1; set k_c := p.2.1; set k_v := p.2.2.1; set L := p.2.2.2.1; set ω := p.2.2.2.2
  have hd : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd_nat; have hL0 : 0 ≤ L := by linarith
  have hkc : (d : ℝ) + 1 ≤ k_c := by exact_mod_cast hkc_nat
  have hkv : (d : ℝ) + 1 ≤ k_v := by exact_mod_cast hkv_nat
  have hpos_dkv : 0 ≤ ((d : ℝ) * k_v) ^ (3 / 2 : ℝ) * L := by positivity
  have ht1 : vaidyaF (k_c + 1) (d + 1) * L ≤ 16 * ((k_c : ℝ) ^ (3 / 2 : ℝ) * d) * L :=
    (vaidyaF_mul_L_le (k_c + 1) (d + 1) (k_c : ℝ) (2 * (d : ℝ)) (by positivity) hL0
      (by push_cast; linarith) (by push_cast; linarith)).trans_eq (by ring)
  have ht2 : (d + 1 : ℝ) ^ ω ≤ 2 * ((k_c : ℝ) ^ (3 / 2 : ℝ) * d) * L := by
    have hω := (Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ d + 1) hω_hi).trans_eq
      (by rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.rpow_add (by linarith),
        Real.rpow_one])
    have hmul := mul_le_mul
      (Real.rpow_le_rpow (by positivity) hkc (by norm_num : (0 : ℝ) ≤ 3 / 2))
      (by linarith : (d : ℝ) + 1 ≤ 2 * d) (by positivity) (by positivity)
    exact (hω.trans (hmul.trans_eq (by ring))).trans (le_mul_of_one_le_right (by positivity) hL)
  have ht3 : vaidyaF ((d + 1) * k_v + 1) 1 * L ≤ 8 * ((d : ℝ) * k_v) ^ (3 / 2 : ℝ) * L :=
    (vaidyaF_mul_L_le ((d + 1) * k_v + 1) 1 ((d : ℝ) * k_v) 1 (by positivity) hL0
      (by push_cast; nlinarith) (by norm_num)).trans_eq (by ring)
  have h1 := mul_le_mul_of_nonneg_left (x_le_rpow_three_halves (by linarith : (1 : ℝ) ≤ k_c))
    (Nat.cast_nonneg d)
  have hdkv_le := x_le_rpow_three_halves (by nlinarith : (1 : ℝ) ≤ (d : ℝ) * k_v)
  have ht4 : (d : ℝ) * (k_c + k_v) ≤
      ((k_c : ℝ) ^ (3 / 2 : ℝ) * d + ((d : ℝ) * k_v) ^ (3 / 2 : ℝ)) * L :=
    (by linarith : (d : ℝ) * (k_c + k_v) ≤ _).trans (le_mul_of_one_le_right (by positivity) hL)
  rw [prop1TotalCost_def]; linarith
theorem prop1TotalCost_simplex_le {p : ℕ × ℝ × ℝ} (hp : p ∈ prop1SimplexDomain) :
    prop1TotalCost p.1 (p.1 + 1) (p.1 + 1) p.2.1 p.2.2 ≤
      152 * ((p.1 : ℝ) ^ (3 : ℕ) * p.2.1) := by
  obtain ⟨hd_nat, hL, hω_lo, hω_hi⟩ := mem_prop1SimplexDomain_iff.mp hp
  set d := p.1; set L := p.2.1; set ω := p.2.2
  have hd : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd_nat; have hL0 : 0 ≤ L := by linarith
  have hrp1 : ((d + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) * (d : ℝ) ≤ 4 * (d : ℝ) ^ (3 : ℕ) := by
    push_cast; have h1 := rpow_three_halves_two_mul_le (by positivity)
      (by linarith : (d : ℝ) + 1 ≤ 2 * d) (by positivity)
    have h2 := (Real.rpow_le_rpow_of_exponent_le hd (by norm_num : (3 / 2 : ℝ) ≤ 2)).trans_eq
      (Real.rpow_two (d : ℝ)); nlinarith [(Nat.cast_nonneg d : 0 ≤ (d : ℝ))]
  have hrp2 : ((d : ℝ) * ((d + 1 : ℕ) : ℝ)) ^ (3 / 2 : ℝ) ≤ 4 * (d : ℝ) ^ (3 : ℕ) := by
    push_cast; exact (rpow_three_halves_two_mul_le (by positivity)
      (by nlinarith : (d : ℝ) * (d + 1) ≤ 2 * (d : ℝ) ^ (2 : ℕ)) (by positivity)).trans_eq
      (by rw [sq_rpow_three_halves (by positivity)])
  have hbase := prop1TotalCost_le (p := (d, d + 1, d + 1, L, ω))
    ⟨hd_nat, le_rfl, le_rfl, hL, hω_lo, hω_hi⟩
  dsimp only at hbase; linarith [hbase, mul_le_mul_of_nonneg_right (add_le_add hrp1 hrp2) hL0]
theorem prop2TotalCost_le {p : ℕ × ℕ × ℕ × ℕ × ℝ} (hp : p ∈ prop2Domain) :
    prop2TotalCost p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 ≤
      80 * (((p.2.2.1 : ℝ) ^ (3 / 2 : ℝ) * (p.1 : ℝ) ^ (5 / 2 : ℝ) * (p.2.2.2.1 : ℝ) +
        ((p.2.2.1 : ℝ) * (p.2.1 : ℝ)) ^ (3 / 2 : ℝ) * (p.1 : ℝ)) * p.2.2.2.2) := by
  obtain ⟨hd_nat, hkc_nat, hkv_nat, hA_nat, hL⟩ := mem_prop2Domain_iff.mp hp
  set d := p.1; set k_c := p.2.1; set k_v := p.2.2.1; set cardA := p.2.2.2.1; set L := p.2.2.2.2
  have hd : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd_nat; have hL0 : 0 ≤ L := by linarith
  have hkc : (d : ℝ) + 1 ≤ k_c := by exact_mod_cast hkc_nat
  have hkv : (d : ℝ) + 1 ≤ k_v := by exact_mod_cast hkv_nat
  have hd52 : (d : ℝ) * (d : ℝ) ^ (3 / 2 : ℝ) = (d : ℝ) ^ (5 / 2 : ℝ) := by
    rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, Real.rpow_add (by linarith), Real.rpow_one]
  have hpos1 : 0 ≤ (k_v : ℝ) ^ (3 / 2 : ℝ) * (d : ℝ) ^ (5 / 2 : ℝ) * cardA * L := by positivity
  have hpos2 : 0 ≤ ((k_v : ℝ) * k_c) ^ (3 / 2 : ℝ) * (d : ℝ) * L := by positivity
  have ht1 : vaidyaF (k_c + 1) (d + 1) * L ≤ 16 * (((k_v : ℝ) * k_c) ^ (3 / 2 : ℝ) * d) * L :=
    (vaidyaF_mul_L_le (k_c + 1) (d + 1) ((k_v : ℝ) * k_c) (2 * (d : ℝ)) (by positivity) hL0
      (by push_cast; nlinarith) (by push_cast; linarith)).trans_eq (by ring)
  have ht2a : ((d + 1) * cardA : ℝ) * vaidyaF (d + 2) 1 * L ≤
      8 * ((k_v : ℝ) ^ (3 / 2 : ℝ) * (d : ℝ) ^ (5 / 2 : ℝ) * (cardA : ℝ)) * L := by
    have hvd : vaidyaF (d + 2) 1 ≤ 4 * ((d : ℝ) ^ (3 / 2 : ℝ) * (k_v : ℝ) ^ (3 / 2 : ℝ)) := by
      rw [vaidyaF_def, Nat.cast_one, mul_one]
      exact (rpow_three_halves_two_mul_le (by positivity)
        (by push_cast; nlinarith : ((d + 2 : ℕ) : ℝ) + 1 ≤ 2 * ((d : ℝ) * k_v))
        (by positivity)).trans_eq (by rw [Real.mul_rpow (by positivity) (by positivity)])
    exact (mul_le_mul_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_right (by linarith : (d : ℝ) + 1 ≤ 2 * d) (by positivity)) hvd
      (vaidyaF_nonneg _ _) (by positivity)) hL0).trans_eq (by rw [← hd52]; ring)
  have ht2b : ((d + 2) * cardA : ℝ) *
      (vaidyaF ((d + 1) * k_v + 1) 2 + vaidyaF ((d + 1) * k_v) 1) * L ≤
      72 * ((k_v : ℝ) ^ (3 / 2 : ℝ) * (d : ℝ) ^ (5 / 2 : ℝ) * (cardA : ℝ)) * L := by
    have hsum : vaidyaF ((d + 1) * k_v + 1) 2 + vaidyaF ((d + 1) * k_v) 1 ≤
        24 * ((d : ℝ) ^ (3 / 2 : ℝ) * (k_v : ℝ) ^ (3 / 2 : ℝ)) := by
      linarith [vaidyaF_dkv_le ((d + 1) * k_v + 1) 2 d k_v 2
          (by push_cast; nlinarith) (by norm_num),
        vaidyaF_dkv_le ((d + 1) * k_v) 1 d k_v 1 (by push_cast; nlinarith) (by norm_num)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right
      (by linarith : (d : ℝ) + 2 ≤ 3 * d) (by positivity)) hsum (add_nonneg (vaidyaF_nonneg _ _)
      (vaidyaF_nonneg _ _)) (by positivity)) hL0).trans_eq (by rw [← hd52]; ring)
  have ht3 : vaidyaF (d + 4 + k_v * k_c) (d + 2) * L ≤
      24 * (((k_v : ℝ) * k_c) ^ (3 / 2 : ℝ) * d) * L :=
    (vaidyaF_mul_L_le (d + 4 + k_v * k_c) (d + 2) ((k_v : ℝ) * k_c) (3 * (d : ℝ)) (by positivity)
      hL0 (by push_cast; nlinarith) (by push_cast; linarith)).trans_eq (by ring)
  have ht4 : (d : ℝ) * (k_c + k_v) * (d + 2) ≤ 2 * (((k_v : ℝ) * k_c) ^ (3 / 2 : ℝ) * d) * L := by
    have hd1_half : (d : ℝ) + 1 ≤ ((k_v : ℝ) * k_c) ^ (1 / 2 : ℝ) :=
      (by rw [← Real.rpow_mul (by positivity)]; norm_num :
        (d : ℝ) + 1 = (((d : ℝ) + 1) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)).trans_le
        (Real.rpow_le_rpow (by positivity) (by rw [Real.rpow_two]; nlinarith) (by norm_num))
    have h32 : ((k_v : ℝ) * k_c) * ((k_v : ℝ) * k_c) ^ (1 / 2 : ℝ) =
        ((k_v : ℝ) * k_c) ^ (3 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by nlinarith), Real.rpow_one]
    exact ((mul_le_mul (mul_le_mul_of_nonneg_left (by nlinarith : (k_c : ℝ) + k_v ≤ k_v * k_c)
      (by positivity)) (by linarith : (d : ℝ) + 2 ≤ 2 * ((k_v : ℝ) * k_c) ^ (1 / 2 : ℝ))
      (by positivity) (by positivity)).trans_eq (by rw [← h32]; ring)).trans
      (le_mul_of_one_le_right (by positivity) hL)
  rw [prop2TotalCost_def]; linarith
theorem prop2TotalCost_simplex_le {p : ℕ × ℕ × ℝ} (hp : p ∈ prop2SimplexDomain) :
    prop2TotalCost p.1 (p.1 + 1) (p.1 + 1) p.2.1 p.2.2 ≤
      960 * ((p.1 : ℝ) ^ (4 : ℕ) * (p.2.1 : ℝ) * p.2.2) := by
  obtain ⟨hd_nat, hA_nat, hL⟩ := mem_prop2SimplexDomain_iff.mp hp
  set d := p.1; set cardA := p.2.1; set L := p.2.2
  have hd : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd_nat; have hL0 : 0 ≤ L := by linarith
  have hA : (1 : ℝ) ≤ cardA := Nat.one_le_cast.mpr hA_nat
  have hrp1 : ((d + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) * (d : ℝ) ^ (5 / 2 : ℝ) * (cardA : ℝ) ≤
      4 * ((d : ℝ) ^ (4 : ℕ) * (cardA : ℝ)) := by
    push_cast; have h1 := rpow_three_halves_two_mul_le (by positivity)
      (by linarith : (d : ℝ) + 1 ≤ 2 * d) (by positivity)
    have hpow4 : (d : ℝ) ^ (3 / 2 : ℝ) * (d : ℝ) ^ (5 / 2 : ℝ) = (d : ℝ) ^ (4 : ℕ) := by
      rw [← Real.rpow_add (by linarith), show (3 / 2 : ℝ) + 5 / 2 = ((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    exact (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq
      (by rw [mul_assoc, hpow4])) (by positivity)).trans_eq (by ring)
  have hrp2 : (((d + 1 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ)) ^ (3 / 2 : ℝ) * (d : ℝ) ≤
      8 * ((d : ℝ) ^ (4 : ℕ) * (cardA : ℝ)) := by
    push_cast; have h1 := (rpow_three_halves_mul_le (by positivity) (by nlinarith :
      ((d : ℝ) + 1) * ((d : ℝ) + 1) ≤ 4 * (d : ℝ) ^ (2 : ℕ)) (by positivity)).trans_eq
      (by rw [sq_rpow_three_halves (by positivity)])
    exact (le_trans (mul_le_mul_of_nonneg_right h1 (by positivity))
      (le_mul_of_one_le_right (by positivity) hA)).trans_eq (by ring)
  have hbase := prop2TotalCost_le (p := (d, d + 1, d + 1, cardA, L))
    ⟨hd_nat, le_rfl, le_rfl, hA_nat, hL⟩
  dsimp only at hbase; linarith [hbase, mul_le_mul_of_nonneg_right (add_le_add hrp1 hrp2) hL0]

/-- Action-to-state shrinking propagation time complexity in the general H/V case:
$O([k_c^{1.5} d + (d k_v)^{1.5}] L)$. -/
theorem prop1_complexity_isBigO :
    (fun p : ℕ × ℕ × ℕ × ℝ × ℝ ↦ prop1TotalCost p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      =O[Filter.principal prop1Domain]
    (fun p : ℕ × ℕ × ℕ × ℝ × ℝ ↦ ((p.2.1 : ℝ) ^ (3 / 2 : ℝ) * (p.1 : ℝ) +
      ((p.1 : ℝ) * (p.2.2.1 : ℝ)) ^ (3 / 2 : ℝ)) * p.2.2.2.1) :=
  isBigO_principal_of_nonneg_le 19
    (fun p hp ↦ prop1TotalCost_nonneg (by linarith [(mem_prop1Domain_iff.mp hp).2.2.2.1]) _)
    (fun p hp ↦ by have := (mem_prop1Domain_iff.mp hp).2.2.2.1; positivity)
    fun _ ↦ prop1TotalCost_le
/-- Action-to-state shrinking propagation time complexity when $\mathcal{E}_a$ is a simplex:
$O(d^3 L)$. -/
theorem prop1_simplex_isBigO :
    (fun p : ℕ × ℝ × ℝ ↦ prop1TotalCost p.1 (p.1 + 1) (p.1 + 1) p.2.1 p.2.2)
      =O[Filter.principal prop1SimplexDomain]
    (fun p : ℕ × ℝ × ℝ ↦ (p.1 : ℝ) ^ (3 : ℕ) * p.2.1) :=
  isBigO_principal_of_nonneg_le 152
    (fun p hp ↦ prop1TotalCost_nonneg (by linarith [(mem_prop1SimplexDomain_iff.mp hp).2.1]) _)
    (fun p hp ↦ by have := (mem_prop1SimplexDomain_iff.mp hp).2.1; positivity)
    fun _ ↦ prop1TotalCost_simplex_le
/-- Shrinking action-selection time complexity in the general H/V case:
$O([k_v^{1.5} d^{2.5} |\mathcal{A}| + (k_v k_c)^{1.5} d] L)$. -/
theorem prop2_complexity_isBigO :
    (fun p : ℕ × ℕ × ℕ × ℕ × ℝ ↦ prop2TotalCost p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      =O[Filter.principal prop2Domain]
    (fun p : ℕ × ℕ × ℕ × ℕ × ℝ ↦
      ((p.2.2.1 : ℝ) ^ (3 / 2 : ℝ) * (p.1 : ℝ) ^ (5 / 2 : ℝ) * (p.2.2.2.1 : ℝ) +
        ((p.2.2.1 : ℝ) * (p.2.1 : ℝ)) ^ (3 / 2 : ℝ) * (p.1 : ℝ)) * p.2.2.2.2) :=
  isBigO_principal_of_nonneg_le 80
    (fun p hp ↦ prop2TotalCost_nonneg (by linarith [(mem_prop2Domain_iff.mp hp).2.2.2.2]))
    (fun p hp ↦ by have := (mem_prop2Domain_iff.mp hp).2.2.2.2; positivity)
    fun _ ↦ prop2TotalCost_le
/-- Shrinking action-selection time complexity when $\mathcal{E}$ is a simplex:
$O(d^4 |\mathcal{A}| L)$. -/
theorem prop2_simplex_isBigO :
    (fun p : ℕ × ℕ × ℝ ↦ prop2TotalCost p.1 (p.1 + 1) (p.1 + 1) p.2.1 p.2.2)
      =O[Filter.principal prop2SimplexDomain]
    (fun p : ℕ × ℕ × ℝ ↦ (p.1 : ℝ) ^ (4 : ℕ) * (p.2.1 : ℝ) * p.2.2) :=
  isBigO_principal_of_nonneg_le 960
    (fun p hp ↦ prop2TotalCost_nonneg (by linarith [(mem_prop2SimplexDomain_iff.mp hp).2.2]))
    (fun p hp ↦ by have := (mem_prop2SimplexDomain_iff.mp hp).2.2; positivity)
    fun _ ↦ prop2TotalCost_simplex_le
end VaidyaBounds

end Papers.arxiv_2408_04385
