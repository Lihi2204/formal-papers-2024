module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Kristian Haugland, "A generalization of
   the hexastix arrangement to higher dimensions", arXiv:2408.07112 (v1),
   https://arxiv.org/abs/2408.07112. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.PermutohedralLattice.Basic
public import PaperLib.Geometry.Euclidean.PermutohedralLattice.Volume
public import Mathlib.Analysis.Convex.Extreme
public import Papers.arxiv_2408_07112.PrismDefs

/-!
# Five-Dimensional Extended-Cyclic Voronoi Polytope and 90 Extreme Vertices

Formalization of the four-dimensional Voronoi cross-section polytope in $H_4$ for $n = 5$ and its
90 extreme vertices from Section 4 ("Generalized prisms") of Jan Kristian Haugland, *"A
generalization of the hexastix arrangement to higher dimensions"*, `arXiv:2408.07112v1`, verified
under standard Lean axioms:

1. **Extended-cyclic halfspace polytope**: `prismFiveBaseNormal` $(0, 1, 3, -1, -3)$, the 20
   extended cyclic permutations `prismFiveUnitPerm` indexed by $(\mathbb{Z}/5\mathbb{Z})^{\times}
   \times (\mathbb{Z}/5\mathbb{Z})$, the orthogonal coordinate-permutation isometries
   `extendedCyclicIsometry`, and the polytope `prismFivePolytope` defined by
   $\sum_{k=1}^5 p_k x_k \le \frac{5}{4}$ over all extended cyclic permutations $p$.
2. **90 extreme vertices from 7 orbit generators**: `prismFiveVertexGen` and `prismFiveVertices`
   (`card_prismFiveVertices : prismFiveVertices.card = 90`), with every vertex proved to belong to
   `Set.extremePoints ℝ prismFivePolytope`.
3. **Facet `F_0` and fan-simplex data**: orthogonal foot `prismFiveFoot`, base facet
   `prismFiveFacet0`, its 18 boundary vertices `prismFiveFacet0Vert`, and the 32 fan tetrahedra
   `prismFiveFacet0Simplex` / four-simplices `prismFiveFaceSimplex`.

## Main declarations

* `Papers.«arxiv-2408.07112».prismFiveBaseNormal`,
  `Papers.«arxiv-2408.07112».prismFiveUnitPerm`,
  `Papers.«arxiv-2408.07112».extendedCyclicIsometry`,
  `Papers.«arxiv-2408.07112».prismFivePolytope`,
  `Papers.«arxiv-2408.07112».mem_prismFivePolytope_iff`,
  `Papers.«arxiv-2408.07112».mem_prismFivePolytope_iff_units`
* `Papers.«arxiv-2408.07112».prismFiveVertexGen`,
  `Papers.«arxiv-2408.07112».prismFiveVertices`,
  `Papers.«arxiv-2408.07112».card_prismFiveVertices`,
  `Papers.«arxiv-2408.07112».mem_prismFiveVertices_iff`,
  `Papers.«arxiv-2408.07112».prismFiveVertices_subset_polytope`,
  `Papers.«arxiv-2408.07112».mem_extremePoints_prismFivePolytope_of_mem_vertices`
* `Papers.«arxiv-2408.07112».prismFiveFoot`,
  `Papers.«arxiv-2408.07112».prismFiveFacet0`,
  `Papers.«arxiv-2408.07112».prismFiveFacet0Vert`,
  `Papers.«arxiv-2408.07112».prismFiveFacet0Simplex`,
  `Papers.«arxiv-2408.07112».prismFiveFaceSimplex`

## Source correspondence

* `main.tex` (`arXiv:2408.07112v1`), Section 4 ("Generalized
  prisms"), Example 4.2 ($n = 5$):
  - Extended-cyclic halfspace characterization $\sum_{k=1}^5 p_k x_k \le \frac{5}{4}$:
    `prismFiveBaseNormal`, `prismFivePolytope`, `mem_prismFivePolytope_iff`,
    `mem_prismFivePolytope_iff_units`.
  - Vertex orbits of the 7 generators and extreme-point verification:
    `prismFiveVertexGen`, `prismFiveVertices`, `card_prismFiveVertices`,
    `prismFiveVertices_subset_polytope`, `mem_extremePoints_prismFivePolytope_of_mem_vertices`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2408_07112

open Finset Submodule
open scoped EuclideanSpace RealInnerProductSpace

/-! ### 1. Extended-cyclic permutations, orthogonal isometries, and halfspace polytope -/

/-- Base facet normal `(0, 1, 3, -1, -3)` for the `n = 5` Voronoi cross-section polytope. -/
def prismFiveBaseNormal : Fin 5 → ℝ := ![0, 1, 3, -1, -3]

/-- Definitional unfolding of `prismFiveBaseNormal`. -/
theorem prismFiveBaseNormal_def : prismFiveBaseNormal = ![0, 1, 3, -1, -3] := by rfl

/-- Integer form `(0, 1, 3, -1, -3)` of `prismFiveBaseNormal`. -/
@[expose]
def prismFiveBaseNormalInt : Fin 5 → ℤ := ![0, 1, 3, -1, -3]

/-- Coordinate cast link between `prismFiveBaseNormalInt` and `prismFiveBaseNormal`. -/
@[simp, grind =]
theorem coe_prismFiveBaseNormalInt (k : Fin 5) :
    (prismFiveBaseNormalInt k : ℝ) = prismFiveBaseNormal k := by
  fin_cases k <;> simp [prismFiveBaseNormal, prismFiveBaseNormalInt]

/-- Computable integer evaluation of `prismFiveBaseNormalInt ∘ extendedCyclicPerm 5 ab.1 ab.2`. -/
@[expose]
def prismFivePermBaseInt (ab : ℤ × ℤ) (k : Fin 5) : ℤ :=
  prismFiveBaseNormalInt ⟨Int.natMod (ab.1 * ((k : ℕ) + 1) + ab.2 - 1) 5,
    Int.natMod_lt (by decide)⟩

/-- Definitional unfolding of `prismFivePermBaseInt`. -/
theorem prismFivePermBaseInt_def (ab : ℤ × ℤ) (k : Fin 5) :
    prismFivePermBaseInt ab k =
      prismFiveBaseNormalInt ⟨Int.natMod (ab.1 * ((k : ℕ) + 1) + ab.2 - 1) 5,
        Int.natMod_lt (by decide)⟩ := by rfl

/-- Parametrization of the 20 extended cyclic permutations on `Fin 5` by `(ZMod 5)ˣ × ZMod 5`. -/
def prismFiveUnitPerm (g : (ZMod 5)ˣ × ZMod 5) : Equiv.Perm (Fin 5) :=
  extendedCyclicPerm 5 (g.1.val.val : ℤ) (g.2.val : ℤ) (ZMod.val_coe_unit_coprime g.1)

/-- Definitional unfolding of `prismFiveUnitPerm`. -/
theorem prismFiveUnitPerm_def (g : (ZMod 5)ˣ × ZMod 5) :
    prismFiveUnitPerm g =
      extendedCyclicPerm 5 (g.1.val.val : ℤ) (g.2.val : ℤ)
        (ZMod.val_coe_unit_coprime g.1) := by rfl

/-- Evaluation formula for `prismFiveUnitPerm`. -/
@[simp, grind =]
theorem prismFiveUnitPerm_apply (g : (ZMod 5)ˣ × ZMod 5) (k : Fin 5) :
    prismFiveUnitPerm g k =
      extendedCyclicPerm 5 (g.1.val.val : ℤ) (g.2.val : ℤ)
        (ZMod.val_coe_unit_coprime g.1) k := by rfl

/-- Agreement between `prismFiveBaseNormalInt ∘ prismFiveUnitPerm g` and `prismFivePermBaseInt`. -/
theorem prismFiveBaseNormalInt_unitPerm (g : (ZMod 5)ˣ × ZMod 5) (k : Fin 5) :
    prismFiveBaseNormalInt (prismFiveUnitPerm g k) =
      prismFivePermBaseInt ((g.1.val.val : ℤ), (g.2.val : ℤ)) k := by
  rw [prismFiveUnitPerm_apply, extendedCyclicPerm_apply]; rfl

private lemma card_prismFiveUnitIndex : Fintype.card ((ZMod 5)ˣ × ZMod 5) = 20 := by decide

/-- Every extended cyclic permutation on `Fin 5` equals `prismFiveUnitPerm g` for some `g`. -/
theorem exists_prismFiveUnitPerm_eq (a b : ℤ) (ha : Nat.Coprime a.natAbs 5) :
    ∃ g : (ZMod 5)ˣ × ZMod 5, extendedCyclicPerm 5 a b ha = prismFiveUnitPerm g := by
  let u : (ZMod 5)ˣ := ZMod.unitOfIsCoprime a (Int.isCoprime_iff_gcd_eq_one.2 ha)
  have hu : Nat.Coprime (u.val.val : ℤ).natAbs 5 := by
    rw [Int.natAbs_natCast]; exact ZMod.val_coe_unit_coprime u
  have heq : Euclidean.extendedCyclicPerm 5 a b ha =
      Euclidean.extendedCyclicPerm 5 (u.val.val : ℤ) ((b : ZMod 5).val : ℤ) hu :=
    Euclidean.extendedCyclicPerm_congr ha hu
      (by rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val,
        ZMod.coe_unitOfIsCoprime])
      (by rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val])
  refine ⟨(u, (b : ZMod 5)), ?_⟩
  ext k
  have hk := congrArg (fun σ : Equiv.Perm (Fin 5) ↦ (σ k : ℕ)) heq
  simpa only [prismFiveUnitPerm_apply, extendedCyclicPerm_apply,
    Euclidean.extendedCyclicPerm_apply, Fin.val_mk] using hk

/-- The 20-facet Voronoi cross-section polytope in `H_4` cut out by `∑ k, p_k x_k ≤ 5 / 4` over all
extended cyclic permutations `p` of `(0, 1, 3, -1, -3)`. -/
def prismFivePolytope : Set (Euclidean.zeroSumHyperplane 4) :=
  {x | ∀ (a b : ℤ) (ha : Nat.Coprime a.natAbs 5),
    ∑ k : Fin 5, prismFiveBaseNormal (extendedCyclicPerm 5 a b ha k) *
      (x : EuclideanSpace ℝ (Fin 5)) k ≤ 5 / 4}

/-- Definitional unfolding of `prismFivePolytope`. -/
theorem prismFivePolytope_def :
    prismFivePolytope =
      {x : Euclidean.zeroSumHyperplane 4 | ∀ (a b : ℤ) (ha : Nat.Coprime a.natAbs 5),
        ∑ k : Fin 5, prismFiveBaseNormal (extendedCyclicPerm 5 a b ha k) *
          (x : EuclideanSpace ℝ (Fin 5)) k ≤ 5 / 4} := by rfl

/-- Membership characterization for `prismFivePolytope`. -/
@[simp, grind =]
theorem mem_prismFivePolytope_iff {x : Euclidean.zeroSumHyperplane 4} :
    x ∈ prismFivePolytope ↔
      ∀ (a b : ℤ) (ha : Nat.Coprime a.natAbs 5),
        ∑ k : Fin 5, prismFiveBaseNormal (extendedCyclicPerm 5 a b ha k) *
          (x : EuclideanSpace ℝ (Fin 5)) k ≤ 5 / 4 := by rfl

/-- Finite 20-facet characterization of `prismFivePolytope` over `(ZMod 5)ˣ × ZMod 5`. -/
theorem mem_prismFivePolytope_iff_units {x : Euclidean.zeroSumHyperplane 4} :
    x ∈ prismFivePolytope ↔
      ∀ g : (ZMod 5)ˣ × ZMod 5,
        ∑ k : Fin 5, prismFiveBaseNormal (prismFiveUnitPerm g k) *
          (x : EuclideanSpace ℝ (Fin 5)) k ≤ 5 / 4 := by
  rw [mem_prismFivePolytope_iff]
  refine ⟨fun h g ↦ h (g.1.val.val : ℤ) (g.2.val : ℤ) (ZMod.val_coe_unit_coprime g.1),
    fun h a b ha ↦ ?_⟩
  obtain ⟨g, hg⟩ := exists_prismFiveUnitPerm_eq a b ha
  simpa only [hg, prismFiveUnitPerm_apply] using h g

/-- Linearity of `∑ k, f k * (α • x₁ + β • x₂)_k` on `H_4`. -/
theorem prismFiveLinDotComb (f : Fin 5 → ℝ) (α β : ℝ)
    (x₁ x₂ : Euclidean.zeroSumHyperplane 4) :
    (∑ k : Fin 5, f k * ((α • x₁ + β • x₂ : Euclidean.zeroSumHyperplane 4) :
      EuclideanSpace ℝ (Fin 5)) k) =
    α * (∑ k : Fin 5, f k * (x₁ : EuclideanSpace ℝ (Fin 5)) k) +
    β * (∑ k : Fin 5, f k * (x₂ : EuclideanSpace ℝ (Fin 5)) k) := by
  simp only [Submodule.coe_add, SetLike.val_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The origin belongs to `prismFivePolytope`. -/
theorem zero_mem_prismFivePolytope : (0 : Euclidean.zeroSumHyperplane 4) ∈ prismFivePolytope :=
  fun _ _ _ ↦ by simp; norm_num

/-- `prismFivePolytope` is convex. -/
theorem convex_prismFivePolytope : Convex ℝ prismFivePolytope := by
  intro x₁ hx₁ x₂ hx₂ α β hα hβ hαβ a b ha
  rw [mem_prismFivePolytope_iff] at hx₁ hx₂
  rw [prismFiveLinDotComb]; nlinarith [hx₁ a b ha, hx₂ a b ha]

/-- `prismFivePolytope` is closed. -/
theorem isClosed_prismFivePolytope : IsClosed prismFivePolytope := by
  have heq : prismFivePolytope = ⋂ g : (ZMod 5)ˣ × ZMod 5,
      {x : Euclidean.zeroSumHyperplane 4 |
        ∑ k : Fin 5, prismFiveBaseNormal (prismFiveUnitPerm g k) *
          (x : EuclideanSpace ℝ (Fin 5)) k ≤ 5 / 4} := by
    ext x; simp only [Set.mem_iInter, Set.mem_ofPred_eq, mem_prismFivePolytope_iff_units]
  rw [heq]; exact isClosed_iInter fun g ↦ isClosed_le (by fun_prop) continuous_const

/-- Orthogonal coordinate-permutation linear isometry on `H_4` induced by `Equiv.Perm (Fin 5)`. -/
noncomputable def permZeroSumIsometry (σ : Equiv.Perm (Fin 5)) :
    Euclidean.zeroSumHyperplane 4 ≃ₗᵢ[ℝ] Euclidean.zeroSumHyperplane 4 where
  toFun x := ⟨WithLp.toLp 2 (fun k ↦ (x : EuclideanSpace ℝ (Fin 5)) (σ k)), by
    rw [Euclidean.mem_zeroSumHyperplane_iff]
    change ∑ k : Fin 5, (x : EuclideanSpace ℝ (Fin 5)) (σ k) = 0
    rw [Equiv.sum_comp σ (fun k ↦ (x : EuclideanSpace ℝ (Fin 5)) k)]
    exact Euclidean.sum_coe_zeroSumHyperplane x⟩
  map_add' _ _ := by ext k; rfl
  map_smul' _ _ := by ext k; rfl
  invFun x := ⟨WithLp.toLp 2 (fun k ↦ (x : EuclideanSpace ℝ (Fin 5)) (σ.symm k)), by
    rw [Euclidean.mem_zeroSumHyperplane_iff]
    change ∑ k : Fin 5, (x : EuclideanSpace ℝ (Fin 5)) (σ.symm k) = 0
    rw [Equiv.sum_comp σ.symm (fun k ↦ (x : EuclideanSpace ℝ (Fin 5)) k)]
    exact Euclidean.sum_coe_zeroSumHyperplane x⟩
  left_inv x := by ext k; exact congrArg (x : EuclideanSpace ℝ (Fin 5)) (σ.apply_symm_apply k)
  right_inv x := by ext k; exact congrArg (x : EuclideanSpace ℝ (Fin 5)) (σ.symm_apply_apply k)
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Submodule.norm_coe, ← Submodule.norm_coe,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    exact Equiv.sum_comp σ (fun k ↦ ((x : EuclideanSpace ℝ (Fin 5)) k) ^ 2)

/-- Coordinate evaluation for `permZeroSumIsometry`. -/
@[simp, grind =]
theorem coe_permZeroSumIsometry_apply (σ : Equiv.Perm (Fin 5))
    (x : Euclidean.zeroSumHyperplane 4) (k : Fin 5) :
    (permZeroSumIsometry σ x : EuclideanSpace ℝ (Fin 5)) k =
      (x : EuclideanSpace ℝ (Fin 5)) (σ k) := by rfl

/-- Orthogonal coordinate-permutation linear isometry on `H_4` induced by `extendedCyclicPerm 5`. -/
noncomputable def extendedCyclicIsometry (a b : ℤ) (ha : Nat.Coprime a.natAbs 5) :
    Euclidean.zeroSumHyperplane 4 ≃ₗᵢ[ℝ] Euclidean.zeroSumHyperplane 4 :=
  permZeroSumIsometry (extendedCyclicPerm 5 a b ha)

/-- Definitional coordinate formula for `extendedCyclicIsometry`. -/
theorem extendedCyclicIsometry_def (a b : ℤ) (ha : Nat.Coprime a.natAbs 5)
    (x : Euclidean.zeroSumHyperplane 4) :
    (extendedCyclicIsometry a b ha x : EuclideanSpace ℝ (Fin 5)) =
      WithLp.toLp 2
        (fun k ↦ (x : EuclideanSpace ℝ (Fin 5)) (extendedCyclicPerm 5 a b ha k)) := by rfl

/-- Coordinate evaluation for `extendedCyclicIsometry`. -/
@[simp, grind =]
theorem coe_extendedCyclicIsometry_apply (a b : ℤ) (ha : Nat.Coprime a.natAbs 5)
    (x : Euclidean.zeroSumHyperplane 4) (k : Fin 5) :
    (extendedCyclicIsometry a b ha x : EuclideanSpace ℝ (Fin 5)) k =
      (x : EuclideanSpace ℝ (Fin 5)) (extendedCyclicPerm 5 a b ha k) := by rfl

/-- Identity specialization `extendedCyclicIsometry 1 0 _ x = x`. -/
@[simp]
theorem extendedCyclicIsometry_one_zero (x : Euclidean.zeroSumHyperplane 4) :
    extendedCyclicIsometry 1 0 (by decide) x = x := by
  ext k; rw [coe_extendedCyclicIsometry_apply, extendedCyclicPerm_apply]; fin_cases k <;> rfl

/-- Inverse of `extendedCyclicIsometry` equals another `extendedCyclicIsometry`. -/
theorem extendedCyclicIsometry_symm_eq (a b : ℤ) (ha : Nat.Coprime a.natAbs 5) :
    (extendedCyclicIsometry a b ha).symm =
      extendedCyclicIsometry (((a : ZMod 5)⁻¹).val : ℤ) (-(((a : ZMod 5)⁻¹).val : ℤ) * b)
        (ZMod.val_coe_unit_coprime
          (ZMod.unitOfIsCoprime a (Int.isCoprime_iff_gcd_eq_one.2 ha))⁻¹) := by
  ext x k; change (x : EuclideanSpace ℝ (Fin 5)) ((extendedCyclicPerm 5 a b ha)⁻¹ k) = _
  rw [extendedCyclicPerm_inv]; rfl

/-- Composition of two `extendedCyclicIsometry` maps is an `extendedCyclicIsometry`. -/
theorem extendedCyclicIsometry_apply_apply (a₁ b₁ a₂ b₂ : ℤ)
    (ha₁ : Nat.Coprime a₁.natAbs 5) (ha₂ : Nat.Coprime a₂.natAbs 5)
    (x : Euclidean.zeroSumHyperplane 4) :
    extendedCyclicIsometry a₁ b₁ ha₁ (extendedCyclicIsometry a₂ b₂ ha₂ x) =
      extendedCyclicIsometry (a₂ * a₁) (a₂ * b₁ + b₂)
        (Int.natAbs_mul a₂ a₁ ▸ ha₂.mul_left ha₁) x := by
  ext k; change (x : EuclideanSpace ℝ (Fin 5))
    ((extendedCyclicPerm 5 a₂ b₂ ha₂ * extendedCyclicPerm 5 a₁ b₁ ha₁) k) = _
  rw [extendedCyclicPerm_mul]; rfl

private lemma mem_polytope_of_isometry (a b : ℤ) (ha : Nat.Coprime a.natAbs 5)
    {x : Euclidean.zeroSumHyperplane 4}
    (hx : extendedCyclicIsometry a b ha x ∈ prismFivePolytope) : x ∈ prismFivePolytope := by
  rw [mem_prismFivePolytope_iff] at hx ⊢
  intro a' b' ha'
  have hcomp := hx (a' * a) (a' * b + b') (Int.natAbs_mul a' a ▸ ha'.mul_left ha)
  have hmul := extendedCyclicPerm_mul 5 a' b' a b ha' ha
  have hsum : (∑ k : Fin 5, prismFiveBaseNormal
      (extendedCyclicPerm 5 (a' * a) (a' * b + b') (Int.natAbs_mul a' a ▸ ha'.mul_left ha) k) *
        (extendedCyclicIsometry a b ha x : EuclideanSpace ℝ (Fin 5)) k) =
      ∑ k : Fin 5, prismFiveBaseNormal (extendedCyclicPerm 5 a' b' ha' k) *
        (x : EuclideanSpace ℝ (Fin 5)) k := by
    simp_rw [← hmul, coe_extendedCyclicIsometry_apply, Equiv.Perm.mul_apply]
    exact Equiv.sum_comp (extendedCyclicPerm 5 a b ha)
      (fun j ↦ prismFiveBaseNormal (extendedCyclicPerm 5 a' b' ha' j) *
        (x : EuclideanSpace ℝ (Fin 5)) j)
  linarith

/-- `extendedCyclicIsometry` preserves membership in `prismFivePolytope`. -/
theorem extendedCyclicIsometry_mem_prismFivePolytope_iff (a b : ℤ)
    (ha : Nat.Coprime a.natAbs 5) (x : Euclidean.zeroSumHyperplane 4) :
    extendedCyclicIsometry a b ha x ∈ prismFivePolytope ↔ x ∈ prismFivePolytope := by
  refine ⟨mem_polytope_of_isometry a b ha, fun hx ↦ ?_⟩
  let aInv : ℤ := (((a : ZMod 5)⁻¹).val : ℤ)
  let haInv : Nat.Coprime aInv.natAbs 5 :=
    ZMod.val_coe_unit_coprime (ZMod.unitOfIsCoprime a (Int.isCoprime_iff_gcd_eq_one.2 ha))⁻¹
  refine mem_polytope_of_isometry aInv (-aInv * b) haInv ?_
  rwa [← extendedCyclicIsometry_symm_eq a b ha, (extendedCyclicIsometry a b ha).symm_apply_apply]

/-! ### 2. The 7 vertex generators and 90 extreme vertices -/

/-- Common integer denominator `1529424 = lcm(12, 36, 52, 76, 516, 16)`. -/
@[expose]
def prismFiveScale : ℕ := 1529424

/-- Definitional unfolding of `prismFiveScale`. -/
theorem prismFiveScale_def : prismFiveScale = 1529424 := by rfl

/-- Integer numerators (scaled by `1529424`) of the 7 vertex generators of `prismFivePolytope`. -/
@[expose]
def prismFiveGenInt : Fin 7 → Fin 5 → ℤ
  | 0 => ![509808, -127452, -127452, -127452, -127452]
  | 1 => ![-509808, 127452, 127452, 127452, 127452]
  | 2 => ![382356, -382356, -127452, 254904, -127452]
  | 3 => ![127452, 127452, -297388, 339872, -297388]
  | 4 => ![323532, 323532, -264708, -117648, -264708]
  | 5 => ![261612, 261612, 60372, -140868, -442728]
  | 6 => ![394212, -109668, 246012, -154128, -376428]

/-- The 7 vertex generators in `H_4` whose extended cyclic permutations give the 90 vertices of
`prismFivePolytope`. -/
noncomputable def prismFiveVertexGen : Fin 7 → Euclidean.zeroSumHyperplane 4
  | 0 => ⟨WithLp.toLp 2 ![1 / 3, -1 / 12, -1 / 12, -1 / 12, -1 / 12],
      by rw [Euclidean.mem_zeroSumHyperplane_iff, Fin.sum_univ_five]; norm_num⟩
  | 1 => ⟨WithLp.toLp 2 ![-1 / 3, 1 / 12, 1 / 12, 1 / 12, 1 / 12],
      by rw [Euclidean.mem_zeroSumHyperplane_iff, Fin.sum_univ_five]; norm_num⟩
  | 2 => ⟨WithLp.toLp 2 ![1 / 4, -1 / 4, -1 / 12, 1 / 6, -1 / 12],
      by rw [Euclidean.mem_zeroSumHyperplane_iff, Fin.sum_univ_five]; norm_num⟩
  | 3 => ⟨WithLp.toLp 2 ![1 / 12, 1 / 12, -7 / 36, 2 / 9, -7 / 36],
      by rw [Euclidean.mem_zeroSumHyperplane_iff, Fin.sum_univ_five]; norm_num⟩
  | 4 => ⟨WithLp.toLp 2 ![11 / 52, 11 / 52, -9 / 52, -1 / 13, -9 / 52],
      by rw [Euclidean.mem_zeroSumHyperplane_iff, Fin.sum_univ_five]; norm_num⟩
  | 5 => ⟨WithLp.toLp 2 ![13 / 76, 13 / 76, 3 / 76, -7 / 76, -11 / 38],
      by rw [Euclidean.mem_zeroSumHyperplane_iff, Fin.sum_univ_five]; norm_num⟩
  | 6 => ⟨WithLp.toLp 2 ![133 / 516, -37 / 516, 83 / 516, -13 / 129, -127 / 516],
      by rw [Euclidean.mem_zeroSumHyperplane_iff, Fin.sum_univ_five]; norm_num⟩

/-- Coordinate relation between `prismFiveVertexGen` and `prismFiveGenInt / 1529424`. -/
theorem coe_prismFiveVertexGen_eq_div (r : Fin 7) (k : Fin 5) :
    (prismFiveVertexGen r : EuclideanSpace ℝ (Fin 5)) k =
      (prismFiveGenInt r k : ℝ) / (prismFiveScale : ℝ) := by
  fin_cases r <;> fin_cases k <;> norm_num [prismFiveVertexGen, prismFiveGenInt, prismFiveScale]

/-- Definitional unfolding of `prismFiveVertexGen` via `prismFiveGenInt`. -/
theorem prismFiveVertexGen_def (r : Fin 7) :
    (prismFiveVertexGen r : EuclideanSpace ℝ (Fin 5)) =
      WithLp.toLp 2 (fun k ↦ (prismFiveGenInt r k : ℝ) / (prismFiveScale : ℝ)) := by
  ext k; exact coe_prismFiveVertexGen_eq_div r k

/-- Embed zero-sum integer 5-tuples divided by `prismFiveScale` into `zeroSumHyperplane 4`. -/
noncomputable def prismFiveIntEmb :
    {v : Fin 5 → ℤ // ∑ k : Fin 5, v k = 0} ↪ Euclidean.zeroSumHyperplane 4 where
  toFun v := ⟨WithLp.toLp 2 (fun k ↦ (v.1 k : ℝ) / (prismFiveScale : ℝ)), by
    rw [Euclidean.mem_zeroSumHyperplane_iff]
    change ∑ k : Fin 5, (v.1 k : ℝ) / (prismFiveScale : ℝ) = 0
    rw [← Finset.sum_div, ← Int.cast_sum, v.2, Int.cast_zero, zero_div]⟩
  inj' u v huv := by
    ext k
    have hk : (u.1 k : ℝ) / (prismFiveScale : ℝ) = (v.1 k : ℝ) / (prismFiveScale : ℝ) :=
      congrArg (fun z : Euclidean.zeroSumHyperplane 4 ↦ (z : EuclideanSpace ℝ (Fin 5)) k) huv
    exact Int.cast_inj.1 ((div_left_inj₀ (by norm_num [prismFiveScale])).1 hk)

private def genOrbitInt (r : Fin 7) (g : (ZMod 5)ˣ × ZMod 5) (k : Fin 5) : ℤ :=
  prismFiveGenInt r ⟨Int.natMod ((g.1.val.val : ℤ) * ((k : ℕ) + 1) + (g.2.val : ℤ) - 1) 5,
    Int.natMod_lt (by decide)⟩

private lemma genOrbitInt_eq_perm (r : Fin 7) (g : (ZMod 5)ˣ × ZMod 5) (k : Fin 5) :
    genOrbitInt r g k = prismFiveGenInt r (prismFiveUnitPerm g k) := by
  rw [prismFiveUnitPerm_apply, extendedCyclicPerm_apply]; rfl

private lemma sum_genOrbitInt (r : Fin 7) (g : (ZMod 5)ˣ × ZMod 5) :
    ∑ k : Fin 5, genOrbitInt r g k = 0 := by
  simp_rw [genOrbitInt_eq_perm]
  rw [Equiv.sum_comp (prismFiveUnitPerm g) (prismFiveGenInt r)]
  fin_cases r <;> decide

private def genOrbit5 (r : Fin 7) (g : (ZMod 5)ˣ × ZMod 5) : ℤ × ℤ × ℤ × ℤ × ℤ :=
  let v := genOrbitInt r g; (v 0, v 1, v 2, v 3, v 4)

private def genOrbitAB (r : Fin 7) (a : Fin 4) (b : Fin 5) : ℤ × ℤ × ℤ × ℤ × ℤ :=
  let f (k : Fin 5) :=
    prismFiveGenInt r ⟨((a.val + 1) * (k.val + 1) + b.val + 4) % 5, Nat.mod_lt _ (by decide)⟩
  (f 0, f 1, f 2, f 3, f 4)

private def canonAB (p : Fin 7 × Fin 4 × Fin 5) : Bool :=
  match p.1 with
  | 0 | 1 => p.2.1 == 0
  | 3 | 4 => p.2.1 == 0 || p.2.1 == 1
  | _ => true

private lemma card_canonAB :
    (Finset.univ.filter fun p : Fin 7 × Fin 4 × Fin 5 ↦ canonAB p).card = 90 := by decide

private def canonWitness (r : Fin 7) (a : Fin 4) (b : Fin 5) : Fin 7 × Fin 4 × Fin 5 :=
  match r with
  | 0 | 1 =>
    let b' : Fin 5 := match a with
      | 0 => b
      | 1 => match b with | 0 => 3 | 1 => 1 | 2 => 4 | 3 => 2 | 4 => 0
      | 2 => match b with | 0 => 4 | 1 => 1 | 2 => 3 | 3 => 0 | 4 => 2
      | 3 => match b with | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 4 | 4 => 3
    (r, 0, b')
  | 3 | 4 =>
    if a = 2 then (r, 1, ⟨(8 - b.val) % 5, Nat.mod_lt _ (by decide)⟩)
    else if a = 3 then (r, 0, ⟨(8 - b.val) % 5, Nat.mod_lt _ (by decide)⟩)
    else (r, a, b)
  | _ => (r, a, b)

private lemma canonAB_witness_ok_list :
    (List.finRange 7).all (fun r ↦
      (List.finRange 4).all (fun a ↦
        (List.finRange 5).all (fun b ↦
          canonAB (canonWitness r a b) &&
          (genOrbitAB (canonWitness r a b).1 (canonWitness r a b).2.1
            (canonWitness r a b).2.2 == genOrbitAB r a b)))) = true := by decide

private lemma canonAB_witness_ok (p : Fin 7 × Fin 4 × Fin 5) :
    canonAB (canonWitness p.1 p.2.1 p.2.2) = true ∧
    genOrbitAB (canonWitness p.1 p.2.1 p.2.2).1
      (canonWitness p.1 p.2.1 p.2.2).2.1
      (canonWitness p.1 p.2.1 p.2.2).2.2 = genOrbitAB p.1 p.2.1 p.2.2 := by
  have h := canonAB_witness_ok_list
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true, beq_iff_eq] at h
  exact h p.1 p.2.1 p.2.2

private def recoverCanon (t : ℤ × ℤ × ℤ × ℤ × ℤ) : Option (Fin 7 × Fin 4 × Fin 5) :=
  (List.finRange 7).findSome? fun r ↦
    (List.finRange 4).findSome? fun a ↦
      (List.finRange 5).findSome? fun b ↦
        if canonAB (r, a, b) && genOrbitAB r a b == t then some (r, a, b) else none

private lemma recoverCanon_eq_some_list :
    (List.finRange 7).all (fun r ↦
      (List.finRange 4).all (fun a ↦
        (List.finRange 5).all (fun b ↦
          !canonAB (r, a, b) || (recoverCanon (genOrbitAB r a b) == some (r, a, b))))) = true := by
  decide

private lemma recoverCanon_eq_some (p : Fin 7 × Fin 4 × Fin 5) (hp : canonAB p = true) :
    recoverCanon (genOrbitAB p.1 p.2.1 p.2.2) = some p := by
  have h := recoverCanon_eq_some_list
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq] at h
  rcases h p.1 p.2.1 p.2.2 with hfalse | heq
  · simp [hp] at hfalse
  · exact heq

private def prismFiveVertTuples : Finset (ℤ × ℤ × ℤ × ℤ × ℤ) :=
  (Finset.univ.filter fun p : Fin 7 × Fin 4 × Fin 5 ↦ canonAB p).image
    fun p ↦ genOrbitAB p.1 p.2.1 p.2.2

private lemma card_prismFiveVertTuples : prismFiveVertTuples.card = 90 := by
  rw [prismFiveVertTuples, Finset.card_image_of_injOn ?_, card_canonAB]
  intro p₁ hp₁ p₂ hp₂ h
  have h1 := recoverCanon_eq_some p₁ (Finset.mem_filter.1 hp₁).2
  have h2 := recoverCanon_eq_some p₂ (Finset.mem_filter.1 hp₂).2
  dsimp only at h
  rw [h, h2] at h1
  exact (Option.some.inj h1).symm

private lemma unit_val_sub_one_natMod (u : (ZMod 5)ˣ) (b : ZMod 5) (k : Fin 5) :
    ((u.val.val : ℤ) * ((k : ℕ) + 1) + (b.val : ℤ) - 1).natMod 5 =
      ((u.val.val - 1 + 1) * (k.val + 1) + b.val + 4) % 5 := by
  have h1 : 1 ≤ u.val.val := by
    have h0 : u.val.val ≠ 0 := fun h ↦ by
      have hc := ZMod.val_coe_unit_coprime u
      rw [h] at hc; revert hc; decide
    omega
  rw [Nat.sub_add_cancel h1]
  have heq : (u.val.val : ℤ) * ((k : ℕ) + 1) + (b.val : ℤ) - 1 =
      ((u.val.val * (k.val + 1) + b.val + 4 : ℕ) : ℤ) + (-1) * 5 := by push_cast; ring
  rw [heq, Int.natMod, Int.add_mul_emod_self_right, show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl,
    ← Int.natCast_emod, Int.toNat_natCast]

private lemma genOrbitAB_eq_orbit5 (r : Fin 7) (g : (ZMod 5)ˣ × ZMod 5) :
    have h1 : 1 ≤ g.1.val.val := by
      have h0 : g.1.val.val ≠ 0 := fun h ↦ by
        have hc := ZMod.val_coe_unit_coprime g.1
        rw [h] at hc; revert hc; decide
      omega
    have hlt : g.1.val.val - 1 < 4 := by have := ZMod.val_lt g.1.val; omega
    genOrbitAB r ⟨g.1.val.val - 1, hlt⟩ ⟨g.2.val, ZMod.val_lt g.2⟩ = genOrbit5 r g := by
  intro h1 hlt
  have hv : ∀ k : Fin 5, ((g.1.val.val - 1 + 1) * (k.val + 1) + g.2.val + 4) % 5 =
      ((g.1.val.val : ℤ) * ((k : ℕ) + 1) + (g.2.val : ℤ) - 1).natMod 5 :=
    fun k ↦ (unit_val_sub_one_natMod g.1 g.2 k).symm
  simp only [genOrbitAB, genOrbit5, genOrbitInt, hv]

private lemma mem_prismFiveVertTuples_iff (t : ℤ × ℤ × ℤ × ℤ × ℤ) :
    t ∈ prismFiveVertTuples ↔ ∃ (r : Fin 7) (g : (ZMod 5)ˣ × ZMod 5), genOrbit5 r g = t := by
  rw [prismFiveVertTuples, Finset.mem_image]
  constructor
  · rintro ⟨⟨r, a, b⟩, -, rfl⟩
    have ha5 : a.val + 1 < 5 := by omega
    have hcop : Nat.Coprime (a.val + 1) 5 := by fin_cases a <;> decide
    let u : (ZMod 5)ˣ := ZMod.unitOfIsCoprime (a.val + 1 : ℕ) (Nat.isCoprime_iff_coprime.2 hcop)
    have hu : u.val.val = a.val + 1 := by
      have : (u.val : ZMod 5) = ((a.val + 1 : ℕ) : ZMod 5) := ZMod.coe_unitOfIsCoprime _ _
      rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt ha5]
    let bz : ZMod 5 := (b.val : ZMod 5)
    have hbz : bz.val = b.val := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt b.isLt]
    refine ⟨r, (u, bz), ?_⟩
    have h := genOrbitAB_eq_orbit5 r (u, bz)
    dsimp only at h; rw [← h]
    have ha' : (⟨u.val.val - 1, by omega⟩ : Fin 4) = a := Fin.ext (by simp [hu])
    have hb' : (⟨bz.val, ZMod.val_lt bz⟩ : Fin 5) = b := Fin.ext hbz
    rw [ha', hb']
  · rintro ⟨r, g, hrg⟩
    have h1 : 1 ≤ g.1.val.val := by
      have h0 : g.1.val.val ≠ 0 := fun h ↦ by
        have hc := ZMod.val_coe_unit_coprime g.1
        rw [h] at hc; revert hc; decide
      omega
    have hlt : g.1.val.val - 1 < 4 := by have := ZMod.val_lt g.1.val; omega
    let p : Fin 7 × Fin 4 × Fin 5 := (r, ⟨g.1.val.val - 1, hlt⟩, ⟨g.2.val, ZMod.val_lt g.2⟩)
    obtain ⟨hq, hqg⟩ := canonAB_witness_ok p
    refine ⟨canonWitness p.1 p.2.1 p.2.2,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hq⟩, hqg.trans ?_⟩
    exact (genOrbitAB_eq_orbit5 r g).trans hrg

private lemma prismFiveVertTuples_sum_zero :
    ∀ t ∈ prismFiveVertTuples, t.1 + t.2.1 + t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 = 0 := by
  intro t ht
  rcases (mem_prismFiveVertTuples_iff t).1 ht with ⟨r, g, rfl⟩
  have hs := sum_genOrbitInt r g
  rw [Fin.sum_univ_five] at hs
  simpa [genOrbit5, add_assoc] using hs

private noncomputable def tupleToH4 : (ℤ × ℤ × ℤ × ℤ × ℤ) → Euclidean.zeroSumHyperplane 4 :=
  fun t ↦ Euclidean.meanCenterProj 4
    (WithLp.toLp 2 ![((t.1 : ℝ) / prismFiveScale), ((t.2.1 : ℝ) / prismFiveScale),
      ((t.2.2.1 : ℝ) / prismFiveScale), ((t.2.2.2.1 : ℝ) / prismFiveScale),
      ((t.2.2.2.2 : ℝ) / prismFiveScale)])

private lemma tupleToH4_eq_intEmb (t : ℤ × ℤ × ℤ × ℤ × ℤ)
    (ht : t.1 + t.2.1 + t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 = 0) :
    tupleToH4 t = prismFiveIntEmb ⟨![t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2], by
      rw [Fin.sum_univ_five]; simpa [add_assoc] using ht⟩ := by
  have hmem : WithLp.toLp 2 ![((t.1 : ℝ) / prismFiveScale), ((t.2.1 : ℝ) / prismFiveScale),
      ((t.2.2.1 : ℝ) / prismFiveScale), ((t.2.2.2.1 : ℝ) / prismFiveScale),
      ((t.2.2.2.2 : ℝ) / prismFiveScale)] ∈ Euclidean.zeroSumHyperplane 4 := by
    rw [Euclidean.mem_zeroSumHyperplane_iff, Fin.sum_univ_five]
    have hsumR : ((t.1 : ℝ) + t.2.1 + t.2.2.1 + t.2.2.2.1 + t.2.2.2.2) = 0 := by
      exact_mod_cast ht
    change ((t.1 : ℝ) / prismFiveScale) + ((t.2.1 : ℝ) / prismFiveScale) +
      ((t.2.2.1 : ℝ) / prismFiveScale) + ((t.2.2.2.1 : ℝ) / prismFiveScale) +
      ((t.2.2.2.2 : ℝ) / prismFiveScale) = 0
    rw [← add_div, ← add_div, ← add_div, ← add_div, hsumR, zero_div]
  ext k
  change (Euclidean.meanCenterProj 4 _ : EuclideanSpace ℝ (Fin 5)) k = _
  rw [Euclidean.meanCenterProj_eq_self hmem]
  fin_cases k <;> rfl

/-- The `90`-element `Finset` of extended-cyclic orbit vertices of `prismFiveVertexGen` in `H_4`. -/
noncomputable def prismFiveVertices : Finset (Euclidean.zeroSumHyperplane 4) :=
  by classical exact prismFiveVertTuples.image tupleToH4

/-- Exact cardinality `prismFiveVertices.card = 90`. -/
theorem card_prismFiveVertices : prismFiveVertices.card = 90 := by
  classical
  change (prismFiveVertTuples.image tupleToH4).card = 90
  rw [Finset.card_image_of_injOn ?_, card_prismFiveVertTuples]
  intro t₁ ht₁ t₂ ht₂ heq
  rw [tupleToH4_eq_intEmb t₁ (prismFiveVertTuples_sum_zero t₁ ht₁),
    tupleToH4_eq_intEmb t₂ (prismFiveVertTuples_sum_zero t₂ ht₂)] at heq
  have hk : ∀ k : Fin 5, (![t₁.1, t₁.2.1, t₁.2.2.1, t₁.2.2.2.1, t₁.2.2.2.2] : Fin 5 → ℤ) k =
      ![t₂.1, t₂.2.1, t₂.2.2.1, t₂.2.2.2.1, t₂.2.2.2.2] k :=
    fun k ↦ congrFun (congrArg Subtype.val (prismFiveIntEmb.injective heq)) k
  have h0 := hk 0; have h1 := hk 1; have h2 := hk 2; have h3 := hk 3; have h4 := hk 4
  rcases t₁ with ⟨a₁, b₁, c₁, d₁, e₁⟩; rcases t₂ with ⟨a₂, b₂, c₂, d₂, e₂⟩
  simp_all

/-- Membership in `prismFiveVertices` holds iff the vector is an extended cyclic permutation of one
of the 7 generators `prismFiveVertexGen`. -/
@[simp, grind =]
theorem mem_prismFiveVertices_iff {v : Euclidean.zeroSumHyperplane 4} :
    v ∈ prismFiveVertices ↔
      ∃ (r : Fin 7) (a b : ℤ) (ha : Nat.Coprime a.natAbs 5),
        v = extendedCyclicIsometry a b ha (prismFiveVertexGen r) := by
  classical
  change v ∈ prismFiveVertTuples.image tupleToH4 ↔ _
  rw [Finset.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [tupleToH4_eq_intEmb t (prismFiveVertTuples_sum_zero t ht)]
    rcases (mem_prismFiveVertTuples_iff t).1 ht with ⟨r, g, rfl⟩
    refine ⟨r, (g.1.val.val : ℤ), (g.2.val : ℤ), ZMod.val_coe_unit_coprime g.1, ?_⟩
    ext k
    change ((![genOrbitInt r g 0, genOrbitInt r g 1, genOrbitInt r g 2, genOrbitInt r g 3,
      genOrbitInt r g 4] : Fin 5 → ℤ) k : ℝ) / (prismFiveScale : ℝ) = _
    rw [coe_extendedCyclicIsometry_apply, coe_prismFiveVertexGen_eq_div,
      ← prismFiveUnitPerm_apply g k, ← genOrbitInt_eq_perm r g k]
    fin_cases k <;> rfl
  · rintro ⟨r, a, b, ha, rfl⟩
    obtain ⟨g, hg⟩ := exists_prismFiveUnitPerm_eq a b ha
    have ht : genOrbit5 r g ∈ prismFiveVertTuples :=
      (mem_prismFiveVertTuples_iff _).2 ⟨r, g, rfl⟩
    refine ⟨genOrbit5 r g, ht, ?_⟩
    rw [tupleToH4_eq_intEmb _ (prismFiveVertTuples_sum_zero _ ht)]
    ext k
    change ((![genOrbitInt r g 0, genOrbitInt r g 1, genOrbitInt r g 2, genOrbitInt r g 3,
      genOrbitInt r g 4] : Fin 5 → ℤ) k : ℝ) / (prismFiveScale : ℝ) = _
    rw [coe_extendedCyclicIsometry_apply, coe_prismFiveVertexGen_eq_div, hg,
      ← genOrbitInt_eq_perm r g k]
    fin_cases k <;> rfl

/-- Scaled dot-product identity between an integer functional and a `prismFiveScale`-scaled vector.
-/
theorem prismFiveScaleDotEq (f v : Fin 5 → ℤ) {z : Euclidean.zeroSumHyperplane 4}
    (hz : ∀ k, (z : EuclideanSpace ℝ (Fin 5)) k = (v k : ℝ) / (prismFiveScale : ℝ)) :
    ∑ k : Fin 5, (f k : ℝ) * (z : EuclideanSpace ℝ (Fin 5)) k =
      ((∑ k : Fin 5, f k * v k : ℤ) : ℝ) / (prismFiveScale : ℝ) := by
  rw [Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ by rw [hz k, Int.cast_mul, mul_div_assoc]

private lemma prismFiveGenInt_dot_le :
    ∀ (r : Fin 7) (g : (ZMod 5)ˣ × ZMod 5),
      ∑ k : Fin 5, prismFivePermBaseInt ((g.1.val.val : ℤ), (g.2.val : ℤ)) k *
        prismFiveGenInt r k ≤ 1911780 := by decide

/-- All 90 vertices in `prismFiveVertices` lie in `prismFivePolytope`. -/
theorem prismFiveVertices_subset_polytope :
    (prismFiveVertices : Set (Euclidean.zeroSumHyperplane 4)) ⊆ prismFivePolytope := by
  intro v hv
  rcases mem_prismFiveVertices_iff.1 hv with ⟨r, a, b, ha, rfl⟩
  rw [extendedCyclicIsometry_mem_prismFivePolytope_iff, mem_prismFivePolytope_iff_units]
  intro g
  simp_rw [← coe_prismFiveBaseNormalInt, prismFiveBaseNormalInt_unitPerm]
  rw [prismFiveScaleDotEq _ _ (coe_prismFiveVertexGen_eq_div r)]
  have hint : ((∑ k : Fin 5, prismFivePermBaseInt ((g.1.val.val : ℤ), (g.2.val : ℤ)) k *
      prismFiveGenInt r k : ℤ) : ℝ) ≤ 1911780 := by exact_mod_cast prismFiveGenInt_dot_le r g
  have hscale : (prismFiveScale : ℝ) = 1529424 := by norm_num [prismFiveScale]
  rw [hscale]; linarith

/-! ### 3. Explicit `4 × 4` determinant, `5 × 5` adjugate, and extreme-point proof -/

/-- Closed-form `4 × 4` integer determinant avoiding `Equiv.Perm` enumeration in `decide`. -/
@[expose]
def prismFiveDet4Int (m : Fin 4 → Fin 4 → ℤ) : ℤ :=
  m 0 0 * (m 1 1 * (m 2 2 * m 3 3 - m 2 3 * m 3 2) -
    m 1 2 * (m 2 1 * m 3 3 - m 2 3 * m 3 1) + m 1 3 * (m 2 1 * m 3 2 - m 2 2 * m 3 1)) -
  m 0 1 * (m 1 0 * (m 2 2 * m 3 3 - m 2 3 * m 3 2) -
    m 1 2 * (m 2 0 * m 3 3 - m 2 3 * m 3 0) + m 1 3 * (m 2 0 * m 3 2 - m 2 2 * m 3 0)) +
  m 0 2 * (m 1 0 * (m 2 1 * m 3 3 - m 2 3 * m 3 1) -
    m 1 1 * (m 2 0 * m 3 3 - m 2 3 * m 3 0) + m 1 3 * (m 2 0 * m 3 1 - m 2 1 * m 3 0)) -
  m 0 3 * (m 1 0 * (m 2 1 * m 3 2 - m 2 2 * m 3 1) -
    m 1 1 * (m 2 0 * m 3 2 - m 2 2 * m 3 0) + m 1 2 * (m 2 0 * m 3 1 - m 2 1 * m 3 0))

/-- Closed-form `(i, j)`-cofactor of a `5 × 5` integer matrix. -/
@[expose]
def prismFiveCofactor5Int (M : Fin 5 → Fin 5 → ℤ) (i j : Fin 5) : ℤ :=
  (if (i.val + j.val) % 2 == 0 then 1 else -1) *
    prismFiveDet4Int (fun r c ↦ M (i.succAbove r) (j.succAbove c))

/-- Closed-form adjugate of a `5 × 5` integer matrix. -/
@[expose]
def prismFiveAdj5Int (M : Fin 5 → Fin 5 → ℤ) (i j : Fin 5) : ℤ := prismFiveCofactor5Int M j i

/-- Closed-form determinant of a `5 × 5` integer matrix. -/
@[expose]
def prismFiveDet5Int (M : Fin 5 → Fin 5 → ℤ) : ℤ :=
  ∑ j : Fin 5, M 0 j * prismFiveCofactor5Int M 0 j

/-- Homogeneous linear systems with invertible `5 × 5` integer coefficient matrix have trivial
kernel over `ℝ`. -/
theorem prismFiveEqZeroOfInvertible {M : Fin 5 → Fin 5 → ℤ} (hdet : prismFiveDet5Int M ≠ 0)
    (hmul : ∀ i j : Fin 5, ∑ l : Fin 5, prismFiveAdj5Int M i l * M l j =
      if i = j then prismFiveDet5Int M else 0)
    {d : Fin 5 → ℝ} (hd : ∀ l : Fin 5, ∑ j : Fin 5, (M l j : ℝ) * d j = 0) (i : Fin 5) :
    d i = 0 := by
  have h0 : ∑ l : Fin 5, (prismFiveAdj5Int M i l : ℝ) *
      (∑ j : Fin 5, (M l j : ℝ) * d j) = 0 := by simp [hd]
  have hexp : (∑ l : Fin 5, (prismFiveAdj5Int M i l : ℝ) * (∑ j : Fin 5, (M l j : ℝ) * d j)) =
      ∑ j : Fin 5, ((∑ l : Fin 5, prismFiveAdj5Int M i l * M l j : ℤ) : ℝ) * d j := by
    simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul]; push_cast; rfl
  rw [hexp] at h0; simp_rw [hmul i] at h0
  simp only [apply_ite (Int.cast : ℤ → ℝ), Int.cast_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte] at h0
  exact (mul_eq_zero.1 h0).resolve_left (Int.cast_ne_zero.2 hdet)

private def genTightAB : Fin 7 → Fin 4 → ℤ × ℤ
  | 0 => ![(1, 2), (2, 1), (3, 0), (4, 4)] | 1 => ![(1, 4), (2, 3), (3, 2), (4, 1)]
  | 2 => ![(2, 0), (2, 1), (3, 0), (4, 2)] | 3 => ![(2, 0), (2, 4), (3, 0), (3, 1)]
  | 4 => ![(1, 1), (2, 4), (3, 0), (4, 4)] | 5 => ![(1, 0), (3, 0), (4, 0), (4, 4)]
  | 6 => ![(1, 0), (2, 1), (3, 0), (4, 4)]

private def genSysMat (r : Fin 7) : Fin 5 → Fin 5 → ℤ :=
  Fin.cons (fun _ ↦ 1) (fun j k ↦ prismFivePermBaseInt (genTightAB r j) k)

private lemma gen_tight_certs :
    ∀ r : Fin 7,
      (∀ j : Fin 4, Nat.Coprime (genTightAB r j).1.natAbs 5) ∧
      (∀ j : Fin 4, ∑ k : Fin 5,
        prismFivePermBaseInt (genTightAB r j) k * prismFiveGenInt r k = 1911780) ∧
      prismFiveDet5Int (genSysMat r) ≠ 0 ∧
      (∀ i k : Fin 5, ∑ l : Fin 5, prismFiveAdj5Int (genSysMat r) i l * genSysMat r l k =
        if i = k then prismFiveDet5Int (genSysMat r) else 0) := by decide

private lemma prismFiveVertexGen_mem_extremePoints (r : Fin 7) :
    prismFiveVertexGen r ∈ Set.extremePoints ℝ prismFivePolytope := by
  obtain ⟨hcop, htight, hdet, hmul⟩ := gen_tight_certs r
  have hr_mem : prismFiveVertexGen r ∈ prismFivePolytope := prismFiveVertices_subset_polytope
    (mem_prismFiveVertices_iff.2 ⟨r, 1, 0, by decide,
      (extendedCyclicIsometry_one_zero _).symm⟩)
  rw [mem_extremePoints_iff_left]
  refine ⟨hr_mem, fun x₁ hx₁ x₂ hx₂ ⟨α, β, hα, hβ, hαβ, hcomb⟩ ↦ ?_⟩
  have hd_sys : ∀ l : Fin 5, ∑ k : Fin 5, (genSysMat r l k : ℝ) *
      ((x₁ : EuclideanSpace ℝ (Fin 5)) k - (prismFiveVertexGen r : EuclideanSpace ℝ (Fin 5)) k) =
      0 := by
    refine Fin.cases (by simp [genSysMat, Finset.sum_sub_distrib,
      Euclidean.sum_coe_zeroSumHyperplane]) (fun j ↦ ?_)
    simp only [genSysMat, Fin.cons_succ]
    have hperm : ∀ k : Fin 5, (prismFivePermBaseInt (genTightAB r j) k : ℝ) =
        prismFiveBaseNormal
          (extendedCyclicPerm 5 (genTightAB r j).1 (genTightAB r j).2 (hcop j) k) := fun k ↦ by
      rw [prismFivePermBaseInt, coe_prismFiveBaseNormalInt, extendedCyclicPerm_apply]; rfl
    have h_eq_r : ∑ k : Fin 5, (prismFivePermBaseInt (genTightAB r j) k : ℝ) *
        (prismFiveVertexGen r : EuclideanSpace ℝ (Fin 5)) k = 5 / 4 := by
      rw [prismFiveScaleDotEq _ _ (coe_prismFiveVertexGen_eq_div r), htight j]
      norm_num [prismFiveScale]
    simp_rw [mul_sub, Finset.sum_sub_distrib, h_eq_r]
    have h1 : ∑ k : Fin 5, (prismFivePermBaseInt (genTightAB r j) k : ℝ) *
        (x₁ : EuclideanSpace ℝ (Fin 5)) k ≤ 5 / 4 := by
      simp_rw [hperm]; exact (mem_prismFivePolytope_iff.1 hx₁) _ _ (hcop j)
    have h2 : ∑ k : Fin 5, (prismFivePermBaseInt (genTightAB r j) k : ℝ) *
        (x₂ : EuclideanSpace ℝ (Fin 5)) k ≤ 5 / 4 := by
      simp_rw [hperm]; exact (mem_prismFivePolytope_iff.1 hx₂) _ _ (hcop j)
    have hc := prismFiveLinDotComb (fun k ↦ (prismFivePermBaseInt (genTightAB r j) k : ℝ))
      α β x₁ x₂
    rw [hcomb] at hc; nlinarith
  ext k; exact sub_eq_zero.1 (prismFiveEqZeroOfInvertible hdet hmul hd_sys k)

/-- Every vertex in `prismFiveVertices` is an extreme point of `prismFivePolytope`. -/
theorem mem_extremePoints_prismFivePolytope_of_mem_vertices
    {v : Euclidean.zeroSumHyperplane 4} (hv : v ∈ prismFiveVertices) :
    v ∈ Set.extremePoints ℝ prismFivePolytope := by
  rcases mem_prismFiveVertices_iff.1 hv with ⟨r, a, b, ha, rfl⟩
  let U := extendedCyclicIsometry a b ha
  have hr := mem_extremePoints_iff_left.1 (prismFiveVertexGen_mem_extremePoints r)
  rw [mem_extremePoints_iff_left]
  refine ⟨(extendedCyclicIsometry_mem_prismFivePolytope_iff a b ha _).2 hr.1,
    fun x₁ hx₁ x₂ hx₂ ⟨α, β, hα, hβ, hαβ, hcomb⟩ ↦ ?_⟩
  have hx₁' : U.symm x₁ ∈ prismFivePolytope := by
    rwa [← extendedCyclicIsometry_mem_prismFivePolytope_iff a b ha, U.apply_symm_apply]
  have hx₂' : U.symm x₂ ∈ prismFivePolytope := by
    rwa [← extendedCyclicIsometry_mem_prismFivePolytope_iff a b ha, U.apply_symm_apply]
  have hcomb' : α • U.symm x₁ + β • U.symm x₂ = prismFiveVertexGen r := by
    have h0 := congrArg U.symm hcomb
    simpa [U, map_add, map_smul, LinearIsometryEquiv.symm_apply_apply] using h0
  have heq := hr.2 (U.symm x₁) hx₁' (U.symm x₂) hx₂' ⟨α, β, hα, hβ, hαβ, hcomb'⟩
  exact U.symm.injective (heq.trans (U.symm_apply_apply _).symm)

private lemma sum_all_unit_normals_zero :
    ∀ k : Fin 5, ∑ g : (ZMod 5)ˣ × ZMod 5,
      prismFivePermBaseInt ((g.1.val.val : ℤ), (g.2.val : ℤ)) k = 0 := by decide

/-- If all 20 extended-cyclic facet functionals are nonpositive on `x ∈ H_4`, then `x = 0`. -/
theorem prismFiveEqZeroOfAllFacetsNonpos {x : Euclidean.zeroSumHyperplane 4}
    (hle : ∀ g : (ZMod 5)ˣ × ZMod 5, ∑ k : Fin 5, prismFiveBaseNormal (prismFiveUnitPerm g k) *
      (x : EuclideanSpace ℝ (Fin 5)) k ≤ 0) : x = 0 := by
  have hsum_zero : ∑ g : (ZMod 5)ˣ × ZMod 5,
      (∑ k : Fin 5, prismFiveBaseNormal (prismFiveUnitPerm g k) *
        (x : EuclideanSpace ℝ (Fin 5)) k) = 0 := by
    rw [Finset.sum_comm]
    have h0 : ∀ k : Fin 5, (∑ g : (ZMod 5)ˣ × ZMod 5,
        prismFiveBaseNormal (prismFiveUnitPerm g k)) = 0 := fun k ↦ by
      simp_rw [← coe_prismFiveBaseNormalInt, prismFiveBaseNormalInt_unitPerm]
      exact_mod_cast sum_all_unit_normals_zero k
    simp_rw [← Finset.sum_mul, h0, zero_mul, Finset.sum_const_zero]
  have hall_units : ∀ g : (ZMod 5)ˣ × ZMod 5,
      ∑ k : Fin 5, prismFiveBaseNormal (prismFiveUnitPerm g k) *
        (x : EuclideanSpace ℝ (Fin 5)) k = 0 := fun g ↦
    (Finset.sum_eq_zero_iff_of_nonpos fun g' _ ↦ hle g').1 hsum_zero g (Finset.mem_univ g)
  obtain ⟨hcop, -, hdet, hmul⟩ := gen_tight_certs 0
  have hd_sys : ∀ l : Fin 5, ∑ k : Fin 5, (genSysMat 0 l k : ℝ) *
      (x : EuclideanSpace ℝ (Fin 5)) k = 0 := by
    refine Fin.cases (by simp [genSysMat, Euclidean.sum_coe_zeroSumHyperplane]) (fun j ↦ ?_)
    simp only [genSysMat, Fin.cons_succ]
    obtain ⟨g, hg⟩ := exists_prismFiveUnitPerm_eq (genTightAB 0 j).1 (genTightAB 0 j).2 (hcop j)
    have hperm : ∀ k : Fin 5, (prismFivePermBaseInt (genTightAB 0 j) k : ℝ) =
        prismFiveBaseNormal (prismFiveUnitPerm g k) := fun k ↦ by
      rw [← hg, prismFivePermBaseInt, coe_prismFiveBaseNormalInt, extendedCyclicPerm_apply]; rfl
    simp_rw [hperm]; exact hall_units g
  ext k; exact prismFiveEqZeroOfInvertible hdet hmul hd_sys k

/-! ### 4. Facet `F_0`, orthogonal foot `c_0`, and the 32 fan simplices -/

/-- Integer coordinates (scaled by `1529424`) of `c_0 = (0, 1/16, 3/16, -1/16, -3/16)`. -/
@[expose]
def prismFiveFootInt : Fin 5 → ℤ := ![0, 95589, 286767, -95589, -286767]

/-- Orthogonal foot `c_0 = (0, 1/16, 3/16, -1/16, -3/16) ∈ H_4` of the origin on facet `F_0`. -/
noncomputable def prismFiveFoot : Euclidean.zeroSumHyperplane 4 :=
  prismFiveIntEmb ⟨prismFiveFootInt, by decide⟩

/-- Coordinate formula for `prismFiveFoot`. -/
theorem coe_prismFiveFoot_eq_div (k : Fin 5) :
    (prismFiveFoot : EuclideanSpace ℝ (Fin 5)) k =
      (prismFiveFootInt k : ℝ) / (prismFiveScale : ℝ) := by rfl

/-- Orbit specifications `(genIdx, a, b)` for the 18 vertices lying on facet `F_0`. -/
@[expose]
def prismFiveFacet0Spec : Fin 18 → Fin 7 × ℤ × ℤ
  | 0 => (2, 2, 0) | 1 => (6, 3, 2) | 2 => (3, 2, 3) | 3 => (4, 1, 4) | 4 => (5, 4, 0)
  | 5 => (2, 3, 2) | 6 => (0, 1, 3) | 7 => (2, 3, 0) | 8 => (6, 2, 0) | 9 => (5, 4, 4)
  | 10 => (1, 1, 1) | 11 => (3, 2, 0) | 12 => (6, 4, 4) | 13 => (5, 2, 0) | 14 => (5, 1, 0)
  | 15 => (4, 2, 0) | 16 => (2, 4, 2) | _ => (6, 1, 0)

/-- Scaled integer coordinates of the 18 vertices on facet `F_0`. -/
@[expose]
def prismFiveFacet0Int (v : Fin 18) (k : Fin 5) : ℤ :=
  let s := prismFiveFacet0Spec v
  prismFiveGenInt s.1 ⟨Int.natMod (s.2.1 * ((k : ℕ) + 1) + s.2.2 - 1) 5,
    Int.natMod_lt (by decide)⟩

/-- The 18 vertices of `prismFivePolytope` lying on facet `F_0`. -/
noncomputable def prismFiveFacet0Vert (v : Fin 18) : Euclidean.zeroSumHyperplane 4 :=
  prismFiveIntEmb ⟨prismFiveFacet0Int v, by revert v; decide⟩

/-- Coordinate formula for `prismFiveFacet0Vert`. -/
theorem coe_prismFiveFacet0Vert_eq_div (v : Fin 18) (k : Fin 5) :
    (prismFiveFacet0Vert v : EuclideanSpace ℝ (Fin 5)) k =
      (prismFiveFacet0Int v k : ℝ) / (prismFiveScale : ℝ) := by rfl

/-- Every `prismFiveFacet0Vert v` belongs to `prismFiveVertices`. -/
theorem prismFiveFacet0Vert_mem_vertices (v : Fin 18) :
    prismFiveFacet0Vert v ∈ prismFiveVertices := by
  have hcop : Nat.Coprime (prismFiveFacet0Spec v).2.1.natAbs 5 := by revert v; decide
  refine mem_prismFiveVertices_iff.2
    ⟨(prismFiveFacet0Spec v).1, (prismFiveFacet0Spec v).2.1, (prismFiveFacet0Spec v).2.2, hcop, ?_⟩
  ext k
  rw [coe_prismFiveFacet0Vert_eq_div, coe_extendedCyclicIsometry_apply,
    coe_prismFiveVertexGen_eq_div, extendedCyclicPerm_apply]
  rfl

private lemma foot_comb_int :
    ∀ k : Fin 5, 360 * prismFiveFootInt k =
      27 * (5 * prismFiveFacet0Int 0 k + 4 * prismFiveFacet0Int 10 k) +
        117 * prismFiveFacet0Int 15 k := by decide

/-- `prismFiveFoot` belongs to `convexHull ℝ (prismFiveVertices : Set _)`. -/
theorem prismFiveFoot_mem_convexHull_vertices :
    prismFiveFoot ∈ convexHull ℝ (prismFiveVertices : Set (Euclidean.zeroSumHyperplane 4)) := by
  let m : Euclidean.zeroSumHyperplane 4 :=
    (5 / 9 : ℝ) • prismFiveFacet0Vert 0 + (4 / 9 : ℝ) • prismFiveFacet0Vert 10
  have hm : m ∈ convexHull ℝ (prismFiveVertices : Set (Euclidean.zeroSumHyperplane 4)) :=
    (convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ (prismFiveFacet0Vert_mem_vertices 0))
      (subset_convexHull ℝ _ (prismFiveFacet0Vert_mem_vertices 10))
      ⟨5 / 9, 4 / 9, by norm_num, by norm_num, by norm_num, rfl⟩
  have hc0 : prismFiveFoot = (27 / 40 : ℝ) • m + (13 / 40 : ℝ) • prismFiveFacet0Vert 15 := by
    ext k; simp only [m, Submodule.coe_add, SetLike.val_smul, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, coe_prismFiveFoot_eq_div, coe_prismFiveFacet0Vert_eq_div]
    have hk : 360 * (prismFiveFootInt k : ℝ) =
        27 * (5 * (prismFiveFacet0Int 0 k : ℝ) + 4 * (prismFiveFacet0Int 10 k : ℝ)) +
          117 * (prismFiveFacet0Int 15 k : ℝ) := by exact_mod_cast foot_comb_int k
    have hscale : (prismFiveScale : ℝ) ≠ 0 := by norm_num [prismFiveScale]
    field_simp; linarith
  rw [hc0]; exact (convex_convexHull ℝ _).segment_subset hm
    (subset_convexHull ℝ _ (prismFiveFacet0Vert_mem_vertices 15))
    ⟨27 / 40, 13 / 40, by norm_num, by norm_num, by norm_num, rfl⟩

/-- Base facet `F_0 = {z ∈ prismFivePolytope | ∑ k, prismFiveBaseNormal k * z_k = 5 / 4}`. -/
def prismFiveFacet0 : Set (Euclidean.zeroSumHyperplane 4) :=
  {z ∈ prismFivePolytope |
    ∑ k : Fin 5, prismFiveBaseNormal k * (z : EuclideanSpace ℝ (Fin 5)) k = 5 / 4}

/-- Definitional unfolding of `prismFiveFacet0`. -/
theorem prismFiveFacet0_def :
    prismFiveFacet0 = {z ∈ prismFivePolytope |
      ∑ k : Fin 5, prismFiveBaseNormal k * (z : EuclideanSpace ℝ (Fin 5)) k = 5 / 4} := by rfl

/-- Membership characterization for `prismFiveFacet0`. -/
@[simp, grind =]
theorem mem_prismFiveFacet0_iff {z : Euclidean.zeroSumHyperplane 4} :
    z ∈ prismFiveFacet0 ↔ z ∈ prismFivePolytope ∧
      ∑ k : Fin 5, prismFiveBaseNormal k * (z : EuclideanSpace ℝ (Fin 5)) k = 5 / 4 := by rfl

/-- `prismFiveFacet0` is convex. -/
theorem convex_prismFiveFacet0 : Convex ℝ prismFiveFacet0 :=
  fun _ hx₁ _ hx₂ _ _ hα hβ hαβ ↦ ⟨convex_prismFivePolytope hx₁.1 hx₂.1 hα hβ hαβ,
    by rw [prismFiveLinDotComb, hx₁.2, hx₂.2]; linarith⟩

/-- Parameters `(a, b)` of the 11 active 2D faces of `F_0`. -/
@[expose]
def prismFiveActiveFaceAB : Fin 11 → ℤ × ℤ
  | 0 => (1, 1) | 1 => (1, 4) | 2 => (2, 0) | 3 => (2, 1) | 4 => (2, 2) | 5 => (3, 0)
  | 6 => (3, 2) | 7 => (3, 4) | 8 => (4, 0) | 9 => (4, 1) | 10 => (4, 4)

/-- Integer normal vector of the `r`-th active 2D face of `F_0`. -/
@[expose]
def prismFiveActiveNormalInt (r : Fin 11) (k : Fin 5) : ℤ :=
  prismFivePermBaseInt (prismFiveActiveFaceAB r) k

/-- Definitional unfolding of `prismFiveActiveNormalInt`. -/
theorem prismFiveActiveNormalInt_def (r : Fin 11) (k : Fin 5) :
    prismFiveActiveNormalInt r k = prismFivePermBaseInt (prismFiveActiveFaceAB r) k := by rfl

/-- Fan-triangle specification `(faceIdx, v1, v2, v3, oppFacet, prevFacet, nextFacet)`. -/
@[expose]
def prismFiveTriSpec : Fin 32 → Fin 11 × Fin 18 × Fin 18 × Fin 18 × Fin 11 × Fin 11 × Fin 11
  | 0 => (0, 11, 7, 9, 4, 8, 10) | 1 => (1, 5, 2, 4, 8, 9, 2)
  | 2 => (2, 13, 10, 4, 8, 5, 1) | 3 => (2, 13, 4, 5, 1, 8, 9)
  | 4 => (2, 13, 5, 8, 9, 1, 7) | 5 => (3, 17, 15, 16, 7, 10, 5)
  | 6 => (4, 12, 6, 1, 9, 7, 6) | 7 => (4, 12, 1, 3, 6, 9, 8)
  | 8 => (4, 12, 3, 7, 8, 6, 0) | 9 => (4, 12, 7, 9, 0, 8, 10)
  | 10 => (5, 14, 10, 13, 2, 8, 7) | 11 => (5, 14, 13, 16, 7, 2, 3)
  | 12 => (5, 14, 16, 17, 3, 7, 10) | 13 => (6, 3, 0, 1, 9, 8, 4)
  | 14 => (7, 16, 15, 12, 10, 3, 4) | 15 => (7, 16, 12, 6, 4, 10, 9)
  | 16 => (7, 16, 6, 8, 9, 4, 2) | 17 => (7, 16, 8, 13, 2, 9, 5)
  | 18 => (8, 14, 11, 7, 0, 10, 4) | 19 => (8, 14, 7, 3, 4, 0, 6)
  | 20 => (8, 14, 3, 0, 6, 4, 9) | 21 => (8, 14, 0, 2, 9, 6, 1)
  | 22 => (8, 14, 2, 4, 1, 9, 2) | 23 => (8, 14, 4, 10, 2, 1, 5)
  | 24 => (9, 8, 5, 2, 1, 2, 8) | 25 => (9, 8, 2, 0, 8, 1, 6)
  | 26 => (9, 8, 0, 1, 6, 8, 4) | 27 => (9, 8, 1, 6, 4, 6, 7)
  | 28 => (10, 17, 15, 12, 7, 3, 4) | 29 => (10, 17, 12, 9, 4, 7, 0)
  | 30 => (10, 17, 9, 11, 0, 4, 8) | _ => (10, 17, 11, 14, 8, 0, 5)

/-- The `s`-th 3-simplex `convexHull ℝ {c_0, u_{s,1}, u_{s,2}, u_{s,3}}` in facet `F_0`. -/
noncomputable def prismFiveFacet0Simplex (s : Fin 32) : Set (Euclidean.zeroSumHyperplane 4) :=
  let t := prismFiveTriSpec s
  convexHull ℝ ({prismFiveFoot, prismFiveFacet0Vert t.2.1, prismFiveFacet0Vert t.2.2.1,
    prismFiveFacet0Vert t.2.2.2.1} : Set (Euclidean.zeroSumHyperplane 4))

/-- Definitional unfolding of `prismFiveFacet0Simplex`. -/
theorem prismFiveFacet0Simplex_def (s : Fin 32) :
    prismFiveFacet0Simplex s =
      convexHull ℝ ({prismFiveFoot, prismFiveFacet0Vert (prismFiveTriSpec s).2.1,
        prismFiveFacet0Vert (prismFiveTriSpec s).2.2.1,
        prismFiveFacet0Vert (prismFiveTriSpec s).2.2.2.1} :
        Set (Euclidean.zeroSumHyperplane 4)) := by rfl

/-- The `s`-th 4-simplex `convexHull ℝ {0, c_0, u_{s,1}, u_{s,2}, u_{s,3}}` in the cone over `F_0`.
-/
noncomputable def prismFiveFaceSimplex (s : Fin 32) : Set (Euclidean.zeroSumHyperplane 4) :=
  let t := prismFiveTriSpec s
  convexHull ℝ ({0, prismFiveFoot, prismFiveFacet0Vert t.2.1, prismFiveFacet0Vert t.2.2.1,
    prismFiveFacet0Vert t.2.2.2.1} : Set (Euclidean.zeroSumHyperplane 4))

/-- Definitional unfolding of `prismFiveFaceSimplex`. -/
theorem prismFiveFaceSimplex_def (s : Fin 32) :
    prismFiveFaceSimplex s =
      convexHull ℝ ({0, prismFiveFoot, prismFiveFacet0Vert (prismFiveTriSpec s).2.1,
        prismFiveFacet0Vert (prismFiveTriSpec s).2.2.1,
        prismFiveFacet0Vert (prismFiveTriSpec s).2.2.2.1} :
        Set (Euclidean.zeroSumHyperplane 4)) := by rfl

end Papers.arxiv_2408_07112

end
