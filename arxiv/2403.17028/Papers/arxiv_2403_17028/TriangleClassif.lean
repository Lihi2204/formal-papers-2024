module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Matczak, A. Mućka, A. B. Romanowska,
   "Finitely generated dyadic convex sets", arXiv:2403.17028, https://arxiv.org/abs/2403.17028v1,
   DOI: https://doi.org/10.1142/S0218196723500273. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_17028.Triangles

import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Classification of Dyadic Triangles and Representative Triangles

Formalizes dyadic triangles in $\mathbb{D}^2$, first-quadrant representative triangles
$T_{i,j,m,n}$, boundary types, uniqueness of representative right triangles up to dyadic
groupoid isomorphism, the pointed-triangle classification under $\mathrm{GL}(2, \mathbb{D})$,
and the vertex-switching affine equivalences, under standard Lean axioms.

## Main declarations

- `IsDyadicTriangle`, `repTriangle`, `HasTriangleBoundaryType`, `IsFirstQuadrantRep`,
  `IsRepRightTriangle`, `IsRepHatTriangle`, `IsRepOtherTriangle`, `repTriangle_hat_eq_union_right`
- `repRightTriangle_side_left_equiv`, `repRightTriangle_side_bottom_equiv`,
  `repRightTriangle_hypotenuse_equiv`, `hasTriangleBoundaryType_repRightTriangle`,
  `repRightTriangle_equiv_iff`, `repRightTriangle_boundaryType_multiset_eq_iff`
- `forall_axial_dyadicPlane`, `repTriangle_9_15_25_10_linEquiv_3_57_40_0`,
  `repTriangle_10_25_15_9_linEquiv_3_57_40_0`, `repTriangle_12_15_15_12_linEquiv_3_27_24_0`
- `pointed_triangle_equiv_right_or_hat`, `not_linEquiv_right_and_hat`,
  `pointed_triangle_unique_type_classif`, `firstQuadrant_rep_of_dyadicTriangle`,
  `firstQuadrant_groupoidEquiv_of_dyadicTriangle`
- `vertexSwitchAffineEquiv`, `remark_vertexSwitch_image`,
  `repTriangle_12_15_15_12_affineEquiv_3_27_6_0`,
  `not_dyadicGroupoidEquiv_12_15_15_12_and_1_9_2_0`,
  `repTriangle_10_25_15_9_affineEquiv_15_25_21_16`

## Source correspondence

Formalizes Section 6.1 (`main.tex`, lines 984–1239) of K. Matczak, A. Mućka, and
A. B. Romanowska, *Finitely generated dyadic convex sets* (`arXiv:2403.17028v1`), including
Lemma 6.1 (`L:firstquadr`), boundary types and right-triangle uniqueness (`main.tex:1043–1047`),
Proposition 6.2 (`P:classif`, in sharp two-type form), and Remark 6.3 (`main.tex:1066–1239`).

## Formalization Notes

1. **Axiality in $\mathbb{D}^2$ and overlap of type (c) with type (b) in Proposition 6.2
   (`P:classif`, `main.tex:1051–1059`) and Remark 6.3 (`main.tex:1069, 1086`)**:
   Over the PID $\mathbb{D} = \mathbb{Z}[1/2]$, *every* vector $v \in \mathbb{D}^2$ lies in the
   $\mathrm{SL}(2, \mathbb{Z}) \le \mathrm{GL}(2, \mathbb{D})$ orbit of the $x$-axis
   (`forall_axial_dyadicPlane`, `axial_counterexample_points`), and `P:classif` type (c) overlaps
   type (b) under $\mathrm{GL}(2, \mathbb{D})$ fixing the origin: $T_{9,15,25,10}$
   (`IsRepOtherTriangle 9 15 25 10`) and its transpose $T_{10,25,15,9}$ map onto $T_{3,57,40,0}$
   (`repTriangle_9_15_25_10_linEquiv_3_57_40_0`, `repTriangle_10_25_15_9_linEquiv_3_57_40_0`),
   and $T_{12,15,15,12}$ (`IsRepOtherTriangle 12 15 15 12`) maps onto $T_{3,27,24,0}$
   (`repTriangle_12_15_15_12_linEquiv_3_27_24_0`). Thus every pointed dyadic triangle is
   $\mathrm{GL}(2, \mathbb{D})$-equivalent (fixing the origin) to type (a) or type (b)
   (`pointed_triangle_equiv_right_or_hat`), and types (a) and (b) are disjoint
   (`not_linEquiv_right_and_hat`). (Also in `main.tex:1086`, $(10, 25, 15, 9)$ has $j > m$ prior
   to transposition, and $(15, 25, 21, 16)$ has $\gcd(21, 16) = 1$.)
2. **Non-unit scaling by $1/3$ in Remark 6.3 (`main.tex:1084`)**:
   Because $3 \notin \mathbb{D}^\times$, scaling $T_{3,27,6,0}$ by $1/3$ to $T_{1,9,2,0}$ is not
   a dyadic isomorphism (`not_dyadicGroupoidEquiv_12_15_15_12_and_1_9_2_0`, `oddPart |det|`:
   $81 \ne 9$). However, $T_{3,27,6,0}$ itself satisfies `IsRepHatTriangle 3 27 6 0`, giving the
   direct affine equivalence `repTriangle_12_15_15_12_affineEquiv_3_27_6_0`.
-/

public section

open Finset Function Set
open scoped BigOperators Pointwise Affine

namespace Papers.arxiv_2403_17028

/-! ### Dyadic triangles, representative triangles, and boundary types -/

/-- A subset $T \subseteq \mathbb{D}^2$ is a **dyadic triangle** if it is a two-dimensional
dyadic polytope whose real convex hull is spanned by three affinely independent dyadic vertices. -/
def IsDyadicTriangle (T : Set (Fin 2 → DyadicRat)) : Prop :=
  IsDyadicPolytope T ∧ dyadicDim T = 2 ∧ ∃ v : Fin 3 → Fin 2 → DyadicRat,
    AffineIndependent DyadicRat v ∧
    realConvHull T = convexHull ℝ (Set.range (dyadicToRealVec 2 ∘ v))

/-- Unfolding `IsDyadicTriangle`. -/
theorem isDyadicTriangle_def (T : Set (Fin 2 → DyadicRat)) :
    IsDyadicTriangle T = (IsDyadicPolytope T ∧ dyadicDim T = 2 ∧ ∃ v : Fin 3 → Fin 2 → DyadicRat,
      AffineIndependent DyadicRat v ∧
      realConvHull T = convexHull ℝ (Set.range (dyadicToRealVec 2 ∘ v))) := by rfl

/-- Characterization of `IsDyadicTriangle`. -/
@[simp] theorem isDyadicTriangle_iff (T : Set (Fin 2 → DyadicRat)) :
    IsDyadicTriangle T ↔ IsDyadicPolytope T ∧ dyadicDim T = 2 ∧ ∃ v : Fin 3 → Fin 2 → DyadicRat,
      AffineIndependent DyadicRat v ∧
      realConvHull T = convexHull ℝ (Set.range (dyadicToRealVec 2 ∘ v)) := by rfl

/-- Every dyadic triangle is a dyadic polytope. -/
theorem IsDyadicTriangle.isDyadicPolytope {T : Set (Fin 2 → DyadicRat)}
    (hT : IsDyadicTriangle T) : IsDyadicPolytope T := hT.1

/-- Every dyadic triangle has dyadic dimension `2`. -/
theorem IsDyadicTriangle.dyadicDim_eq {T : Set (Fin 2 → DyadicRat)}
    (hT : IsDyadicTriangle T) : dyadicDim T = 2 := hT.2.1

/-- Underlying `DyadicGroupoid` of a dyadic triangle. -/
noncomputable def IsDyadicTriangle.toDyadicGroupoid {T : Set (Fin 2 → DyadicRat)}
    (hT : IsDyadicTriangle T) : DyadicGroupoid (Fin 2 → DyadicRat) :=
  hT.isDyadicPolytope.toDyadicGroupoid

/-- Unfolding `IsDyadicTriangle.toDyadicGroupoid`. -/
theorem IsDyadicTriangle.toDyadicGroupoid_def {T : Set (Fin 2 → DyadicRat)}
    (hT : IsDyadicTriangle T) :
    hT.toDyadicGroupoid = hT.isDyadicPolytope.toDyadicGroupoid := by rfl

/-- Carrier of `IsDyadicTriangle.toDyadicGroupoid`. -/
@[simp] theorem IsDyadicTriangle.coe_toDyadicGroupoid {T : Set (Fin 2 → DyadicRat)}
    (hT : IsDyadicTriangle T) : (hT.toDyadicGroupoid : Set (Fin 2 → DyadicRat)) = T := by rfl

private lemma range_fin3_eq {α : Type*} (a b c : α) :
    Set.range ![a, b, c] = ({a, b, c} : Set α) := by
  ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨i, h⟩ ↦ by subst h; fin_cases i <;> simp,
    by rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]⟩

/-- `IsDyadicTriangle T` holds if and only if $T = \mathrm{conv}_{\mathbb{D}}\{v_0, v_1, v_2\}$
for three dyadic vertices with `det2 (v₁ - v₀) (v₂ - v₀) ≠ 0`. -/
theorem isDyadicTriangle_iff_exists_det2 (T : Set (Fin 2 → DyadicRat)) :
    IsDyadicTriangle T ↔ ∃ v₀ v₁ v₂ : Fin 2 → DyadicRat,
      det2 (v₁ - v₀) (v₂ - v₀) ≠ 0 ∧ T = dyadicConvHull {v₀, v₁, v₂} := by
  constructor
  · rintro ⟨hP, _, v, hv_ind, hv_rc⟩
    refine ⟨v 0, v 1, v 2, ?_, ?_⟩
    · rw [← affineIndependent_iff_det2_ne_zero]
      have hv_eq : ![v 0, v 1, v 2] = v := by ext i k; fin_cases i <;> rfl
      rwa [hv_eq]
    · have hrc : realConvHull T = realConvHull ({v 0, v 1, v 2} : Set (Fin 2 → DyadicRat)) := by
        rw [hv_rc, realConvHull_def, Set.image_insert_eq, Set.image_insert_eq,
          Set.image_singleton, ← range_fin3_eq]
        congr 2; ext i; fin_cases i <;> rfl
      rw [hP.2.1]; ext x; simp only [mem_dyadicConvHull_iff, hrc]
  · rintro ⟨v₀, v₁, v₂, hdet, rfl⟩
    refine ⟨isDyadicPolytope_triangle, dyadicDim_triangle hdet, ![v₀, v₁, v₂],
      (affineIndependent_iff_det2_ne_zero v₀ v₁ v₂).mpr hdet, ?_⟩
    rw [realConvHull_dyadicConvHull, realConvHull_def, Set.image_insert_eq, Set.image_insert_eq,
      Set.image_singleton, ← range_fin3_eq]
    congr 2; ext i; fin_cases i <;> rfl

/-- The representative dyadic triangle $T_{i,j,m,n}$ in $\mathbb{D}^2$ with vertices
$A = (0, 0)$, $B = (i, j)$, and $C = (m, n)$. -/
noncomputable def repTriangle (i j m n : ℕ) : Set (Fin 2 → DyadicRat) :=
  dyadicConvHull {![0, 0], ![(i : DyadicRat), j], ![(m : DyadicRat), n]}

/-- Unfolding `repTriangle`. -/
theorem repTriangle_def (i j m n : ℕ) :
    repTriangle i j m n =
      dyadicConvHull {![0, 0], ![(i : DyadicRat), j], ![(m : DyadicRat), n]} := by rfl

/-- Membership in `repTriangle i j m n`. -/
@[simp] theorem mem_repTriangle_iff {i j m n : ℕ} {x : Fin 2 → DyadicRat} :
    x ∈ repTriangle i j m n ↔
      x ∈ dyadicConvHull {![0, 0], ![(i : DyadicRat), j], ![(m : DyadicRat), n]} := by rfl

private lemma det2_apply (u v : Fin 2 → DyadicRat) : det2 u v = u 0 * v 1 - v 0 * u 1 := by rfl

private lemma translateEquiv2_apply (t v : Fin 2 → DyadicRat) : translateEquiv2 t v = t + v := by
  change v +ᵥ t = t + v; rw [vadd_eq_add, add_comm]

private lemma repTriangle_det_ne_zero {i j m n : ℕ} (hne : i * n ≠ m * j) :
    det2 (![(i : DyadicRat), j] - ![0, 0]) (![(m : DyadicRat), n] - ![0, 0]) ≠ 0 := fun h0 ↦ by
  rw [det2_apply] at h0
  simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at h0
  exact hne (Nat.cast_injective (R := DyadicRat) (by push_cast; linear_combination h0))

/-- `repTriangle i j m n` is a nondegenerate dyadic triangle whenever $i n \ne m j$. -/
theorem isDyadicTriangle_repTriangle {i j m n : ℕ} (hdet : i * n ≠ m * j) :
    IsDyadicTriangle (repTriangle i j m n) :=
  (isDyadicTriangle_iff_exists_det2 _).mpr ⟨![0, 0], ![(i : DyadicRat), j], ![(m : DyadicRat), n],
    repTriangle_det_ne_zero hdet, repTriangle_def i j m n⟩

/-- First-quadrant representative parameter conditions on $(i, j, m, n)$:
$i < m$, $n < j$, odd $\gcd(i, m)$ and $\gcd(j, n)$, and noncollinearity $i n \ne m j$. -/
def IsFirstQuadrantRep (i j m n : ℕ) : Prop :=
  i < m ∧ n < j ∧ Odd (Nat.gcd i m) ∧ Odd (Nat.gcd j n) ∧ i * n ≠ m * j

/-- Unfolding `IsFirstQuadrantRep`. -/
theorem isFirstQuadrantRep_def (i j m n : ℕ) :
    IsFirstQuadrantRep i j m n =
      (i < m ∧ n < j ∧ Odd (Nat.gcd i m) ∧ Odd (Nat.gcd j n) ∧ i * n ≠ m * j) := by rfl

/-- Characterization of `IsFirstQuadrantRep`. -/
@[simp] theorem isFirstQuadrantRep_iff {i j m n : ℕ} :
    IsFirstQuadrantRep i j m n ↔
      i < m ∧ n < j ∧ Odd (Nat.gcd i m) ∧ Odd (Nat.gcd j n) ∧ i * n ≠ m * j := by rfl

/-- Representative right-triangle parameter conditions: $i = 0$, $n = 0$, $j$ and $m$ odd, and
$0 < j \le m$. -/
def IsRepRightTriangle (i j m n : ℕ) : Prop :=
  i = 0 ∧ n = 0 ∧ Odd j ∧ Odd m ∧ 0 < j ∧ j ≤ m

/-- Unfolding `IsRepRightTriangle`. -/
theorem isRepRightTriangle_def (i j m n : ℕ) :
    IsRepRightTriangle i j m n = (i = 0 ∧ n = 0 ∧ Odd j ∧ Odd m ∧ 0 < j ∧ j ≤ m) := by rfl

/-- Characterization of `IsRepRightTriangle`. -/
@[simp] theorem isRepRightTriangle_iff {i j m n : ℕ} :
    IsRepRightTriangle i j m n ↔ i = 0 ∧ n = 0 ∧ Odd j ∧ Odd m ∧ 0 < j ∧ j ≤ m := by rfl

/-- Representative hat-triangle parameter conditions: $n = 0$, $0 < i$, $2 i \le m$,
odd $\gcd(i, m)$, odd $j > 1$, and $\gcd(i, j) \ne j$. -/
def IsRepHatTriangle (i j m n : ℕ) : Prop :=
  n = 0 ∧ 0 < i ∧ 2 * i ≤ m ∧ Odd (Nat.gcd i m) ∧ Odd j ∧ 1 < j ∧ Nat.gcd i j ≠ j

/-- Unfolding `IsRepHatTriangle`. -/
theorem isRepHatTriangle_def (i j m n : ℕ) :
    IsRepHatTriangle i j m n =
      (n = 0 ∧ 0 < i ∧ 2 * i ≤ m ∧ Odd (Nat.gcd i m) ∧ Odd j ∧ 1 < j ∧ Nat.gcd i j ≠ j) := by rfl

/-- Characterization of `IsRepHatTriangle`. -/
@[simp] theorem isRepHatTriangle_iff {i j m n : ℕ} :
    IsRepHatTriangle i j m n ↔
      n = 0 ∧ 0 < i ∧ 2 * i ≤ m ∧ Odd (Nat.gcd i m) ∧ Odd j ∧ 1 < j ∧ Nat.gcd i j ≠ j := by rfl

/-- Parameter conditions for the third ("other") first-quadrant representative family:
$0 < i < m$, $0 < n < j$, odd $\gcd(i, m)$ and $\gcd(j, n)$, $j \le m$, $i n \ne m j$,
$\gcd(i, j) \notin \{i, j, 1\}$, and $\gcd(m, n) \notin \{m, n, 1\}$. -/
def IsRepOtherTriangle (i j m n : ℕ) : Prop :=
  0 < i ∧ i < m ∧ 0 < n ∧ n < j ∧ Odd (Nat.gcd i m) ∧ Odd (Nat.gcd j n) ∧ j ≤ m ∧
    i * n ≠ m * j ∧ Nat.gcd i j ∉ ({i, j, 1} : Set ℕ) ∧ Nat.gcd m n ∉ ({m, n, 1} : Set ℕ)

/-- Unfolding `IsRepOtherTriangle`. -/
theorem isRepOtherTriangle_def (i j m n : ℕ) :
    IsRepOtherTriangle i j m n =
      (0 < i ∧ i < m ∧ 0 < n ∧ n < j ∧ Odd (Nat.gcd i m) ∧ Odd (Nat.gcd j n) ∧ j ≤ m ∧
        i * n ≠ m * j ∧ Nat.gcd i j ∉ ({i, j, 1} : Set ℕ) ∧
        Nat.gcd m n ∉ ({m, n, 1} : Set ℕ)) := by rfl

/-- Characterization of `IsRepOtherTriangle`. -/
@[simp] theorem isRepOtherTriangle_iff {i j m n : ℕ} :
    IsRepOtherTriangle i j m n ↔
      0 < i ∧ i < m ∧ 0 < n ∧ n < j ∧ Odd (Nat.gcd i m) ∧ Odd (Nat.gcd j n) ∧ j ≤ m ∧
        i * n ≠ m * j ∧ Nat.gcd i j ∉ ({i, j, 1} : Set ℕ) ∧
        Nat.gcd m n ∉ ({m, n, 1} : Set ℕ) := by rfl

/-- Every representative right triangle satisfies `IsFirstQuadrantRep`. -/
theorem IsRepRightTriangle.isFirstQuadrantRep {i j m n : ℕ}
    (h : IsRepRightTriangle i j m n) : IsFirstQuadrantRep i j m n := by
  rcases h with ⟨rfl, rfl, hj_odd, hm_odd, hj_pos, hjm⟩
  exact ⟨by omega, hj_pos, by simpa using hm_odd, by simpa using hj_odd,
    (Nat.mul_pos (lt_of_lt_of_le hj_pos hjm) hj_pos).ne⟩

/-- Every representative hat triangle satisfies `IsFirstQuadrantRep`. -/
theorem IsRepHatTriangle.isFirstQuadrantRep {i j m n : ℕ}
    (h : IsRepHatTriangle i j m n) : IsFirstQuadrantRep i j m n := by
  rcases h with ⟨rfl, hi_pos, him, hgcd_im, hj_odd, hj_gt, _⟩
  exact ⟨by omega, by omega, hgcd_im, by simpa using hj_odd,
    (Nat.mul_pos (by omega : 0 < m) (by omega : 0 < j)).ne⟩

/-- Every representative "other" triangle satisfies `IsFirstQuadrantRep`. -/
theorem IsRepOtherTriangle.isFirstQuadrantRep {i j m n : ℕ}
    (h : IsRepOtherTriangle i j m n) : IsFirstQuadrantRep i j m n :=
  ⟨h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

/-- Every `IsFirstQuadrantRep i j m n` defines a nondegenerate dyadic triangle `repTriangle`
whose points all have nonnegative coordinates in the first quadrant. -/
theorem isDyadicTriangle_of_isFirstQuadrantRep {i j m n : ℕ}
    (h : IsFirstQuadrantRep i j m n) :
    IsDyadicTriangle (repTriangle i j m n) ∧
      ∀ x ∈ repTriangle i j m n, 0 ≤ x 0 ∧ 0 ≤ x 1 := by
  refine ⟨isDyadicTriangle_repTriangle h.2.2.2.2, fun x hx ↦ ?_⟩
  rw [mem_repTriangle_iff, mem_dyadicConvHull_iff, realConvHull_def] at hx
  have hsub : convexHull ℝ (dyadicToRealVec 2 ''
      ({![0, 0], ![(i : DyadicRat), j], ![(m : DyadicRat), n]} : Set (Fin 2 → DyadicRat))) ⊆
      {y : Fin 2 → ℝ | 0 ≤ y 0 ∧ 0 ≤ y 1} :=
    convexHull_min (by rintro _ ⟨w, rfl | rfl | rfl, rfl⟩ <;> simp [dyadicToRealVec_apply])
      fun a ha b hb ca cb hca hcb _ ↦ ⟨add_nonneg (mul_nonneg hca ha.1) (mul_nonneg hcb hb.1),
        add_nonneg (mul_nonneg hca ha.2) (mul_nonneg hcb hb.2)⟩
  exact ⟨dyadicToReal_le_iff.mp (by simpa [dyadicToRealVec_apply] using (hsub hx).1),
    dyadicToReal_le_iff.mp (by simpa [dyadicToRealVec_apply] using (hsub hx).2)⟩

/-- A dyadic triangle $T$ has **boundary type** $(r, s, t)$ if $r, s, t$ are positive odd
integers and $T = \mathrm{conv}_{\mathbb{D}}\{v_0, v_1, v_2\}$ for three affinely independent
dyadic vertices whose three sides $[v_0, v_1]$, $[v_0, v_2]$, and $[v_1, v_2]$ are isomorphic as
`DyadicGroupoid`s to $\mathbb{D}_r$, $\mathbb{D}_s$, and $\mathbb{D}_t$, respectively. -/
def HasTriangleBoundaryType (T : Set (Fin 2 → DyadicRat)) (r s t : ℕ) : Prop :=
  Odd r ∧ 0 < r ∧ Odd s ∧ 0 < s ∧ Odd t ∧ 0 < t ∧
    ∃ v₀ v₁ v₂ : Fin 2 → DyadicRat, det2 (v₁ - v₀) (v₂ - v₀) ≠ 0 ∧
      T = dyadicConvHull {v₀, v₁, v₂} ∧
      Nonempty (DyadicGroupoidEquiv (dyadicConvHullGroupoid {v₀, v₁}) (dyadicUnitInterval r)) ∧
      Nonempty (DyadicGroupoidEquiv (dyadicConvHullGroupoid {v₀, v₂}) (dyadicUnitInterval s)) ∧
      Nonempty (DyadicGroupoidEquiv (dyadicConvHullGroupoid {v₁, v₂}) (dyadicUnitInterval t))

/-- Unfolding `HasTriangleBoundaryType`. -/
theorem hasTriangleBoundaryType_def (T : Set (Fin 2 → DyadicRat)) (r s t : ℕ) :
    HasTriangleBoundaryType T r s t =
      (Odd r ∧ 0 < r ∧ Odd s ∧ 0 < s ∧ Odd t ∧ 0 < t ∧
        ∃ v₀ v₁ v₂ : Fin 2 → DyadicRat, det2 (v₁ - v₀) (v₂ - v₀) ≠ 0 ∧
          T = dyadicConvHull {v₀, v₁, v₂} ∧
          Nonempty (DyadicGroupoidEquiv (dyadicConvHullGroupoid {v₀, v₁}) (dyadicUnitInterval r)) ∧
          Nonempty (DyadicGroupoidEquiv (dyadicConvHullGroupoid {v₀, v₂}) (dyadicUnitInterval s)) ∧
          Nonempty (DyadicGroupoidEquiv (dyadicConvHullGroupoid {v₁, v₂})
            (dyadicUnitInterval t))) := by rfl

/-- Characterization of `HasTriangleBoundaryType`. -/
@[simp] theorem hasTriangleBoundaryType_iff {T : Set (Fin 2 → DyadicRat)} {r s t : ℕ} :
    HasTriangleBoundaryType T r s t ↔
      Odd r ∧ 0 < r ∧ Odd s ∧ 0 < s ∧ Odd t ∧ 0 < t ∧
        ∃ v₀ v₁ v₂ : Fin 2 → DyadicRat, det2 (v₁ - v₀) (v₂ - v₀) ≠ 0 ∧
          T = dyadicConvHull {v₀, v₁, v₂} ∧
          Nonempty (DyadicGroupoidEquiv (dyadicConvHullGroupoid {v₀, v₁}) (dyadicUnitInterval r)) ∧
          Nonempty (DyadicGroupoidEquiv (dyadicConvHullGroupoid {v₀, v₂}) (dyadicUnitInterval s)) ∧
          Nonempty (DyadicGroupoidEquiv (dyadicConvHullGroupoid {v₁, v₂})
            (dyadicUnitInterval t)) := by rfl

private lemma mem_convexHull_combo3 {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} {p₀ p₁ p₂ x : E} (hp₀ : p₀ ∈ S) (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S)
    {c₀ c₁ c₂ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hsum : c₀ + c₁ + c₂ = 1)
    (hx : x = c₀ • p₀ + c₁ • p₁ + c₂ • p₂) : x ∈ convexHull ℝ S := by
  have hmem : ∑ idx : Fin 3, (![c₀, c₁, c₂] idx) • (![p₀, p₁, p₂] idx) ∈ convexHull ℝ S :=
    (convex_convexHull ℝ S).sum_mem (fun idx _ ↦ by fin_cases idx <;> simp [hc₀, hc₁, hc₂])
      (by rw [Fin.sum_univ_three]; exact hsum) (fun idx _ ↦ by
        fin_cases idx <;> [exact subset_convexHull ℝ S hp₀; exact subset_convexHull ℝ S hp₁;
          exact subset_convexHull ℝ S hp₂])
  rw [Fin.sum_univ_three] at hmem; rwa [hx]

/-- Every hat triangle $T_{i, j, m, 0}$ with $0 < i < m$ and $0 < j$ decomposes as the union of
the two right dyadic triangles $ABD$ and $BDC$, where $D = (i, 0)$ is the projection of
$B = (i, j)$ onto the $x$-axis. -/
theorem repTriangle_hat_eq_union_right {i j m : ℕ} (hi : 0 < i) (him : i < m) (hj : 0 < j) :
    repTriangle i j m 0 =
      dyadicConvHull {![0, 0], ![(i : DyadicRat), j], ![(i : DyadicRat), 0]} ∪
        dyadicConvHull {![(i : DyadicRat), j], ![(i : DyadicRat), 0], ![(m : DyadicRat), 0]} := by
  ext x; simp only [mem_repTriangle_iff, Nat.cast_zero, Set.mem_union, mem_dyadicConvHull_iff,
    realConvHull_def]
  let A : Fin 2 → ℝ := dyadicToRealVec 2 ![0, 0]
  let B : Fin 2 → ℝ := dyadicToRealVec 2 ![(i : DyadicRat), j]
  let C : Fin 2 → ℝ := dyadicToRealVec 2 ![(m : DyadicRat), 0]
  let D : Fin 2 → ℝ := dyadicToRealVec 2 ![(i : DyadicRat), 0]
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr hi
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (lt_trans hi him)
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have hmi_pos : (0 : ℝ) < (m : ℝ) - i := sub_pos.mpr (Nat.cast_lt.mpr him)
  constructor
  · intro hx
    have hfin : (dyadicToRealVec 2 ''
        ({![0, 0], ![(i : DyadicRat), j], ![(m : DyadicRat), 0]} : Set (Fin 2 → DyadicRat))) =
        (({A, B, C} : Finset (Fin 2 → ℝ)) : Set (Fin 2 → ℝ)) := by
      simp [A, B, C, Set.image_insert_eq]
    rw [hfin] at hx; obtain ⟨w, hw0, hw1, hsum⟩ := Finset.mem_convexHull'.mp hx
    have hAB : A ≠ B := fun h ↦
      hj_pos.ne (by simpa [A, B, dyadicToRealVec_apply] using congrFun h 1)
    have hAC : A ≠ C := fun h ↦
      hm_pos.ne (by simpa [A, C, dyadicToRealVec_apply] using congrFun h 0)
    have hBC : B ≠ C := fun h ↦
      hj_pos.ne' (by simpa [B, C, dyadicToRealVec_apply] using congrFun h 1)
    have hAB_mem : A ∉ ({B, C} : Finset (Fin 2 → ℝ)) := by simp [hAB, hAC]
    have hBC_mem : B ∉ ({C} : Finset (Fin 2 → ℝ)) := Finset.notMem_singleton.mpr hBC
    have hpair : ({A, B, C} : Finset (Fin 2 → ℝ)).sum (fun z ↦ w z • z) =
        w A • A + w B • B + w C • C := by
      rw [Finset.sum_insert hAB_mem, Finset.sum_insert hBC_mem, Finset.sum_singleton, add_assoc]
    have hw_sum : w A + w B + w C = 1 := by
      rwa [Finset.sum_insert hAB_mem, Finset.sum_insert hBC_mem, Finset.sum_singleton,
        ← add_assoc] at hw1
    have hwA : 0 ≤ w A := hw0 A (Finset.mem_insert_self _ _)
    have hwB : 0 ≤ w B := hw0 B (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hwC : 0 ≤ w C :=
      hw0 C (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    have hx_eq : dyadicToRealVec 2 x = w A • A + w B • B + w C • C := hsum.symm.trans hpair
    have hx0 : dyadicToReal (x 0) = w B * (i : ℝ) + w C * (m : ℝ) := by
      simpa [A, B, C, dyadicToRealVec_apply] using congrFun hx_eq 0
    have hx1 : dyadicToReal (x 1) = w B * (j : ℝ) := by
      simpa [A, B, C, dyadicToRealVec_apply] using congrFun hx_eq 1
    rcases le_or_gt (dyadicToReal (x 0)) ((i : ℝ)) with hx0_le | hx0_gt
    · left
      let uD : ℝ := dyadicToReal (x 0) / (i : ℝ) - w B
      have huD : 0 ≤ uD := sub_nonneg.mpr ((le_div_iff₀ hi_pos).mpr
        (by have := mul_nonneg hwC hm_pos.le; linarith))
      have hw_tri : 0 ≤ 1 - w B - uD := by
        have h2 : dyadicToReal (x 0) / (i : ℝ) ≤ 1 := (div_le_one hi_pos).mpr hx0_le
        dsimp only [uD]; linarith
      refine mem_convexHull_combo3 (p₀ := A) (p₁ := B) (p₂ := D) ⟨![0, 0], by simp, rfl⟩
        ⟨![(i : DyadicRat), j], by simp, rfl⟩ ⟨![(i : DyadicRat), 0], by simp, rfl⟩
        hw_tri hwB huD (by ring) (funext fun k ↦ ?_)
      fin_cases k
      · simp only [Fin.zero_eta, A, B, D, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          dyadicToRealVec_apply, Matrix.cons_val_zero, map_zero, map_natCast, uD]
        field_simp [hi_pos.ne']; ring
      · simp [A, B, D, dyadicToRealVec_apply, hx1]
    · right
      let uC : ℝ := (dyadicToReal (x 0) - (i : ℝ)) / ((m : ℝ) - (i : ℝ))
      have huC_pos : 0 ≤ uC := div_nonneg (by linarith) hmi_pos.le
      have huD_nonneg : 0 ≤ 1 - w B - uC := by
        have h2 : uC ≤ 1 - w B := (div_le_iff₀ hmi_pos).mpr (by nlinarith)
        linarith
      refine mem_convexHull_combo3 (p₀ := B) (p₁ := D) (p₂ := C)
        ⟨![(i : DyadicRat), j], by simp, rfl⟩ ⟨![(i : DyadicRat), 0], by simp, rfl⟩
        ⟨![(m : DyadicRat), 0], by simp, rfl⟩ hwB huD_nonneg huC_pos (by ring) (funext fun k ↦ ?_)
      fin_cases k
      · simp only [Fin.zero_eta, B, C, D, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          dyadicToRealVec_apply, Matrix.cons_val_zero, map_natCast, uC]
        field_simp [hmi_pos.ne']; ring
      · simp [B, C, D, dyadicToRealVec_apply, hx1]
  · have hD_mem : D ∈ convexHull ℝ (dyadicToRealVec 2 ''
        ({![0, 0], ![(i : DyadicRat), j], ![(m : DyadicRat), 0]} : Set (Fin 2 → DyadicRat))) := by
      refine mem_convexHull_combo3 (p₀ := A) (p₁ := B) (p₂ := C) ⟨![0, 0], by simp, rfl⟩
        ⟨![(i : DyadicRat), j], by simp, rfl⟩ ⟨![(m : DyadicRat), 0], by simp, rfl⟩
        (sub_nonneg.mpr ((div_le_one hm_pos).mpr (Nat.cast_le.mpr him.le))) le_rfl
        (div_nonneg hi_pos.le hm_pos.le) (by ring) (funext fun k ↦ ?_)
      fin_cases k <;> simp [A, B, C, D, dyadicToRealVec_apply, div_mul_cancel₀ _ hm_pos.ne']
    rintro (hx | hx) <;> refine convexHull_min ?_ (convex_convexHull ℝ _) hx <;>
      rintro _ ⟨w, rfl | rfl | rfl, rfl⟩ <;>
      first | exact hD_mem | exact subset_convexHull ℝ _ ⟨_, by simp, rfl⟩

/-- Every `IsFirstQuadrantRep i j m n` satisfies $i n \ne m j$. -/
theorem IsFirstQuadrantRep.mul_ne {i j m n : ℕ} (h : IsFirstQuadrantRep i j m n) :
    i * n ≠ m * j := h.2.2.2.2

private lemma natVec2_ne {a₁ b₁ a₂ b₂ : ℕ} (h : a₁ ≠ a₂ ∨ b₁ ≠ b₂) :
    ![(a₁ : DyadicRat), b₁] ≠ ![(a₂ : DyadicRat), b₂] := fun heq ↦ by
  rcases h with ha | hb
  · exact ha (Nat.cast_injective (congrFun heq 0 : (a₁ : DyadicRat) = a₂))
  · exact hb (Nat.cast_injective (congrFun heq 1 : (b₁ : DyadicRat) = b₂))

private lemma linEquivOfMat2_vec (a b c d : DyadicRat) (h : IsUnit (a * d - b * c))
    (x y : DyadicRat) :
    linEquivOfMat2 a b c d h ![x, y] = ![a * x + b * y, c * x + d * y] := rfl

private lemma affineEquivOfMat2_vec (a b c d : DyadicRat) (h : IsUnit (a * d - b * c))
    (x y : DyadicRat) :
    affineEquivOfMat2 a b c d h ![x, y] = ![a * x + b * y, c * x + d * y] := rfl

/-! ### Right triangle side types and boundary-type uniqueness -/

/-- The vertical leg `[(0, 0), (0, j)]` of a right triangle with positive odd height $j$ is
isomorphic as a `DyadicGroupoid` to $\mathbb{D}_j$. -/
theorem repRightTriangle_side_left_equiv {j : ℕ} (hj_odd : Odd j) (hj_pos : 0 < j) :
    Nonempty (DyadicGroupoidEquiv
      (dyadicConvHullGroupoid ({![0, 0], ![0, (j : DyadicRat)]} : Set (Fin 2 → DyadicRat)))
      (dyadicUnitInterval j)) := by
  have hdiff : (![0, (j : DyadicRat)] : Fin 2 → DyadicRat) - ![0, 0] =
      (j : DyadicRat) • ![((0 : ℤ) : DyadicRat), ((1 : ℤ) : DyadicRat)] := by
    apply funext; intro k; rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1) with rfl | rfl <;> simp
  obtain ⟨φ⟩ := (dyadicConvHull_segment_int hj_pos (p := 0) (q := 1) (r := 0) (s := 1)
    (by norm_num) hdiff).2.1
  rw [oddPart_eq_self_of_odd hj_odd] at φ; exact ⟨φ⟩

/-- The horizontal leg `[(0, 0), (m, 0)]` of a right triangle with positive odd base $m$ is
isomorphic as a `DyadicGroupoid` to $\mathbb{D}_m$. -/
theorem repRightTriangle_side_bottom_equiv {m : ℕ} (hm_odd : Odd m) (hm_pos : 0 < m) :
    Nonempty (DyadicGroupoidEquiv
      (dyadicConvHullGroupoid ({![0, 0], ![(m : DyadicRat), 0]} : Set (Fin 2 → DyadicRat)))
      (dyadicUnitInterval m)) := by
  have hdiff : (![(m : DyadicRat), 0] : Fin 2 → DyadicRat) - ![0, 0] =
      (m : DyadicRat) • ![((1 : ℤ) : DyadicRat), ((0 : ℤ) : DyadicRat)] := by
    apply funext; intro k; rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1) with rfl | rfl <;> simp
  obtain ⟨φ⟩ := (dyadicConvHull_segment_int hm_pos (p := 1) (q := 0) (r := 1) (s := 0)
    (by norm_num) hdiff).2.1
  rw [oddPart_eq_self_of_odd hm_odd] at φ; exact ⟨φ⟩

/-- The hypotenuse `[(0, j), (m, 0)]` of a right triangle with positive odd legs $j$ and $m$ is
isomorphic as a `DyadicGroupoid` to $\mathbb{D}_{\gcd(j, m)}$. -/
theorem repRightTriangle_hypotenuse_equiv {j m : ℕ} (hj_odd : Odd j) (hj_pos : 0 < j) :
    Nonempty (DyadicGroupoidEquiv
      (dyadicConvHullGroupoid
        ({![0, (j : DyadicRat)], ![(m : DyadicRat), 0]} : Set (Fin 2 → DyadicRat)))
      (dyadicUnitInterval (Nat.gcd j m))) := by
  let g := Nat.gcd j m
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left m hj_pos
  have hg_odd : Odd g := hj_odd.of_dvd_nat (Nat.gcd_dvd_left j m)
  let p : ℤ := (m / g : ℕ)
  let q : ℤ := -((j / g : ℕ) : ℤ)
  let r : ℤ := Int.gcdA (m : ℤ) (-(j : ℤ))
  let s : ℤ := Int.gcdB (m : ℤ) (-(j : ℤ))
  have hm_eq : (m : ℤ) = (g : ℤ) * p := by
    dsimp [p]; exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right j m)).symm
  have hj_eq : -(j : ℤ) = (g : ℤ) * q := by
    have hZ : (j : ℤ) = (g : ℤ) * ((j / g : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left j m)).symm
    rw [hZ]; dsimp only [q]; ring
  have hrs : r * p + s * q = 1 := by
    have hbez : ((Int.gcd (m : ℤ) (-(j : ℤ)) : ℕ) : ℤ) = (m : ℤ) * r + (-(j : ℤ)) * s :=
      Int.gcd_eq_gcd_ab (m : ℤ) (-(j : ℤ))
    have hgcd_eq : Int.gcd (m : ℤ) (-(j : ℤ)) = g := by
      rw [Int.gcd_neg, Int.gcd_natCast_natCast, Nat.gcd_comm]
    rw [hgcd_eq, hm_eq, hj_eq] at hbez
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hg_pos.ne') (by linear_combination -hbez)
  have hdiff : (![(m : DyadicRat), 0] : Fin 2 → DyadicRat) - ![0, (j : DyadicRat)] =
      (g : DyadicRat) • ![(p : DyadicRat), q] := by
    apply funext; intro k; fin_cases k
    · simp only [Fin.zero_eta, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        sub_zero]
      have := congrArg (Int.cast (R := DyadicRat)) hm_eq; push_cast at this; exact this
    · simp only [Fin.mk_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_zero, zero_sub]
      have := congrArg (Int.cast (R := DyadicRat)) hj_eq; push_cast at this; exact this
  obtain ⟨φ⟩ := (dyadicConvHull_segment_int hg_pos hrs hdiff).2.1
  rw [oddPart_eq_self_of_odd hg_odd] at φ; exact ⟨φ⟩

/-- A representative right triangle $T_{0, j, m, 0}$ with positive odd legs $j, m$ has boundary
type $(j, m, \gcd(j, m))$. -/
theorem hasTriangleBoundaryType_repRightTriangle {j m : ℕ}
    (hj_odd : Odd j) (hm_odd : Odd m) (hj_pos : 0 < j) (hm_pos : 0 < m) :
    HasTriangleBoundaryType (repTriangle 0 j m 0) j m (Nat.gcd j m) := by
  have hg_pos : 0 < Nat.gcd j m := Nat.gcd_pos_of_pos_left m hj_pos
  have hg_odd : Odd (Nat.gcd j m) := hj_odd.of_dvd_nat (Nat.gcd_dvd_left j m)
  rw [hasTriangleBoundaryType_iff]
  exact ⟨hj_odd, hj_pos, hm_odd, hm_pos, hg_odd, hg_pos,
    ![0, 0], ![0, (j : DyadicRat)], ![(m : DyadicRat), 0],
    repTriangle_det_ne_zero (Nat.mul_pos hm_pos hj_pos).ne,
    by simp [repTriangle_def],
    repRightTriangle_side_left_equiv hj_odd hj_pos,
    repRightTriangle_side_bottom_equiv hm_odd hm_pos,
    repRightTriangle_hypotenuse_equiv hj_odd hj_pos⟩

/-- Two ordered pairs $(j_1, m_1)$ and $(j_2, m_2)$ with $0 < j_k \le m_k$ have the same
right-triangle boundary-type multiset $\{j_k, m_k, \gcd(j_k, m_k)\}$ if and only if
$j_1 = j_2$ and $m_1 = m_2$. -/
theorem repRightTriangle_boundaryType_multiset_eq_iff {j₁ m₁ j₂ m₂ : ℕ}
    (hj₁_pos : 0 < j₁) (hjm₁ : j₁ ≤ m₁) (hj₂_pos : 0 < j₂) (hjm₂ : j₂ ≤ m₂) :
    ({j₁, m₁, Nat.gcd j₁ m₁} : Multiset ℕ) = {j₂, m₂, Nat.gcd j₂ m₂} ↔
      j₁ = j₂ ∧ m₁ = m₂ := by
  refine ⟨fun heq ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have max_le : ∀ a b c d : ℕ, 0 < c → c ≤ d →
      ({a, b, Nat.gcd a b} : Multiset ℕ) = {c, d, Nat.gcd c d} → b ≤ d := by
    intro a b c d hc hcd h
    have hg : Nat.gcd c d ≤ c := Nat.gcd_le_left d hc
    have hmem : b ∈ ({c, d, Nat.gcd c d} : Multiset ℕ) := h ▸ by simp
    rcases (by simpa using hmem : b = c ∨ b = d ∨ b = Nat.gcd c d) with rfl | rfl | h' <;> omega
  have hm_eq : m₁ = m₂ :=
    le_antisymm (max_le j₁ m₁ j₂ m₂ hj₂_pos hjm₂ heq) (max_le j₂ m₂ j₁ m₁ hj₁_pos hjm₁ heq.symm)
  subst hm_eq
  have hpair : ({j₁, Nat.gcd j₁ m₁} : Multiset ℕ) = {j₂, Nat.gcd j₂ m₁} := by
    have hswap : ∀ a b c : ℕ, ({a, b, c} : Multiset ℕ) = b ::ₘ ({a, c} : Multiset ℕ) :=
      fun a b c ↦ Multiset.cons_swap a b {c}
    exact (Multiset.cons_inj_right m₁).mp (by rwa [← hswap, ← hswap])
  have j_le : ∀ a b : ℕ, 0 < b → ({a, Nat.gcd a m₁} : Multiset ℕ) = {b, Nat.gcd b m₁} →
      a ≤ b := by
    intro a b hb hp
    have hg : Nat.gcd b m₁ ≤ b := Nat.gcd_le_left m₁ hb
    have hmem : a ∈ ({b, Nat.gcd b m₁} : Multiset ℕ) := hp ▸ by simp
    rcases (by simpa using hmem : a = b ∨ a = Nat.gcd b m₁) with rfl | h' <;> omega
  exact ⟨le_antisymm (j_le j₁ j₂ hj₂_pos hpair) (j_le j₂ j₁ hj₁_pos hpair.symm), rfl⟩

private lemma affineEquiv_map_comboR {E : Type*} [AddCommGroup E] [Module ℝ E]
    (e : E ≃ᵃ[ℝ] E) {c₁ c₂ : ℝ} (hc : c₁ + c₂ = 1) (a b : E) :
    e (c₁ • a + c₂ • b) = c₁ • e a + c₂ • e b := by
  have h1 : c₁ • a + c₂ • b = c₂ • (b -ᵥ a) +ᵥ a := by
    rw [vsub_eq_sub, vadd_eq_add, show c₁ = 1 - c₂ by linarith]; simp [sub_smul, smul_sub]; abel
  have h2 : c₁ • e a + c₂ • e b = c₂ • (e b -ᵥ e a) +ᵥ e a := by
    rw [vsub_eq_sub, vadd_eq_add, show c₁ = 1 - c₂ by linarith]; simp [sub_smul, smul_sub]; abel
  have hsub : e.linear (b -ᵥ a) = e b -ᵥ e a := e.toAffineMap.linear_apply_vsub b a
  rw [h1, h2, e.map_vadd, e.linear.map_smul, hsub]

private lemma affineEquiv_extremePoints_image (e : DyadicAffineEquiv 2)
    {v₀ v₁ v₂ w₀ w₁ w₂ : Fin 2 → DyadicRat}
    (hd₁ : det2 (v₁ - v₀) (v₂ - v₀) ≠ 0) (hd₂ : det2 (w₁ - w₀) (w₂ - w₀) ≠ 0)
    (he : e '' dyadicConvHull {v₀, v₁, v₂} = dyadicConvHull {w₀, w₁, w₂}) :
    e '' ({v₀, v₁, v₂} : Set (Fin 2 → DyadicRat)) = {w₀, w₁, w₂} := by
  let eR := dyadicAffineEquivToReal e
  have hrc : eR '' realConvHull (dyadicConvHull {v₀, v₁, v₂}) =
      realConvHull (dyadicConvHull {w₀, w₁, w₂}) := by
    rw [dyadicAffineEquivToReal_image_realConvHull, he]
  have hext_img : ∀ S : Set (Fin 2 → ℝ), (eR '' S).extremePoints ℝ = eR '' S.extremePoints ℝ := by
    intro S; ext y; simp only [Set.mem_image, mem_extremePoints]; constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      refine ⟨x, ⟨hx, fun a ha b hb ⟨c₁, c₂, hc₁, hc₂, hc12, hcomb⟩ ↦ ?_⟩, rfl⟩
      obtain ⟨hea, heb⟩ := hy (eR a) ⟨a, ha, rfl⟩ (eR b) ⟨b, hb, rfl⟩
        ⟨c₁, c₂, hc₁, hc₂, hc12, by rw [← affineEquiv_map_comboR eR hc12, hcomb]⟩
      exact ⟨eR.injective hea, eR.injective heb⟩
    · rintro ⟨x, ⟨hx, hxt⟩, rfl⟩
      refine ⟨⟨x, hx, rfl⟩,
        fun _ ⟨a, ha, hau⟩ _ ⟨b, hb, hbv⟩ ⟨c₁, c₂, hc₁, hc₂, hc12, hcomb⟩ ↦ ?_⟩
      subst hau hbv
      obtain ⟨hax, hbx⟩ := hxt a ha b hb ⟨c₁, c₂, hc₁, hc₂, hc12, eR.injective
        (by rwa [affineEquiv_map_comboR eR hc12])⟩
      exact ⟨congrArg eR hax, congrArg eR hbx⟩
  have hext := congrArg (fun C : Set (Fin 2 → ℝ) ↦ C.extremePoints ℝ) hrc
  rw [hext_img, extremePoints_triangle hd₁, extremePoints_triangle hd₂] at hext
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩
    have hxR : dyadicToRealVec 2 (e x) ∈
        ({dyadicToRealVec 2 w₀, dyadicToRealVec 2 w₁, dyadicToRealVec 2 w₂} : Set _) := by
      rw [← dyadicAffineEquivToReal_comp_vec, ← hext]
      exact ⟨dyadicToRealVec 2 x, by rcases hx with rfl | rfl | rfl <;> simp, rfl⟩
    rcases hxR with h | h | h <;> [left; (right; left); (right; right)] <;>
      exact dyadicToRealVec_injective 2 h
  · intro hy
    have hyR : dyadicToRealVec 2 y ∈ eR ''
        ({dyadicToRealVec 2 v₀, dyadicToRealVec 2 v₁, dyadicToRealVec 2 v₂} : Set _) := by
      rw [hext]; rcases hy with rfl | rfl | rfl <;> simp
    obtain ⟨_, hmem, hyeq⟩ := hyR
    rcases hmem with rfl | rfl | rfl <;>
      [refine ⟨v₀, by simp, ?_⟩; refine ⟨v₁, by simp, ?_⟩; refine ⟨v₂, by simp, ?_⟩] <;>
      exact dyadicToRealVec_injective 2 (by rwa [← dyadicAffineEquivToReal_comp_vec])

private lemma multiset_perm3 {α : Type*} (x y z : α) :
    (({x, z, y} : Multiset α) = {x, y, z}) ∧ (({y, x, z} : Multiset α) = {x, y, z}) ∧
    (({y, z, x} : Multiset α) = {x, y, z}) ∧ (({z, x, y} : Multiset α) = {x, y, z}) ∧
    (({z, y, x} : Multiset α) = {x, y, z}) :=
  ⟨congrArg _ (Multiset.cons_swap z y 0), Multiset.cons_swap y x {z},
    (congrArg _ (Multiset.cons_swap z x 0)).trans (Multiset.cons_swap y x {z}),
    (Multiset.cons_swap z x {y}).trans (congrArg _ (Multiset.cons_swap z y 0)),
    (Multiset.cons_swap z y {x}).trans
      ((congrArg _ (Multiset.cons_swap z x 0)).trans (Multiset.cons_swap y x {z}))⟩

private lemma three_elem_bijection_pairs {α : Type*} {a₀ a₁ a₂ b₀ b₁ b₂ : α}
    {f : α → α} (hinj : Function.Injective f)
    (ha01 : a₀ ≠ a₁) (ha02 : a₀ ≠ a₂) (ha12 : a₁ ≠ a₂)
    (himg : f '' ({a₀, a₁, a₂} : Set α) = {b₀, b₁, b₂}) :
    (({({f a₀, f a₁} : Set α), {f a₀, f a₂}, {f a₁, f a₂}} : Multiset (Set α))) =
      {{b₀, b₁}, {b₀, b₂}, {b₁, b₂}} := by
  have hmem : ∀ x ∈ ({a₀, a₁, a₂} : Set α), f x = b₀ ∨ f x = b₁ ∨ f x = b₂ := fun x hx ↦ by
    have : f x ∈ ({b₀, b₁, b₂} : Set α) := himg ▸ ⟨x, hx, rfl⟩
    simpa using this
  have hf01 : f a₀ ≠ f a₁ := fun h ↦ ha01 (hinj h)
  have hf02 : f a₀ ≠ f a₂ := fun h ↦ ha02 (hinj h)
  have hf12 : f a₁ ≠ f a₂ := fun h ↦ ha12 (hinj h)
  have hp := multiset_perm3 ({b₀, b₁} : Set α) {b₀, b₂} {b₁, b₂}
  have close_perm : ∀ s : Multiset (Set α),
      (s = {{b₀, b₁}, {b₀, b₂}, {b₁, b₂}} ∨ s = {{b₀, b₁}, {b₁, b₂}, {b₀, b₂}} ∨
       s = {{b₀, b₂}, {b₀, b₁}, {b₁, b₂}} ∨ s = {{b₀, b₂}, {b₁, b₂}, {b₀, b₁}} ∨
       s = {{b₁, b₂}, {b₀, b₁}, {b₀, b₂}} ∨ s = {{b₁, b₂}, {b₀, b₂}, {b₀, b₁}}) →
      s = {{b₀, b₁}, {b₀, b₂}, {b₁, b₂}} := by
    rintro s (rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [rfl, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2]
  rcases hmem a₀ (by simp) with h0 | h0 | h0 <;>
    rcases hmem a₁ (by simp) with h1 | h1 | h1 <;>
    rcases hmem a₂ (by simp) with h2 | h2 | h2
  all_goals first
    | exact absurd (h0.trans h1.symm) hf01
    | exact absurd (h0.trans h2.symm) hf02
    | exact absurd (h1.trans h2.symm) hf12
    | (rw [h0, h1, h2]; done)
    | (rw [h0, h1, h2]; simp only [Set.pair_comm b₁ b₀, Set.pair_comm b₂ b₀, Set.pair_comm b₂ b₁]
       exact close_perm _ (by tauto))

/-- Two representative right triangles $T_{0, j_1, m_1, 0}$ and $T_{0, j_2, m_2, 0}$
($j_k, m_k$ odd and $0 < j_k \le m_k$) are isomorphic as `DyadicGroupoid`s if and only if
$j_1 = j_2$ and $m_1 = m_2$. -/
theorem repRightTriangle_equiv_iff {j₁ m₁ j₂ m₂ : ℕ}
    (h₁ : IsRepRightTriangle 0 j₁ m₁ 0) (h₂ : IsRepRightTriangle 0 j₂ m₂ 0) :
    Nonempty (DyadicGroupoidEquiv
      (isDyadicTriangle_repTriangle h₁.isFirstQuadrantRep.mul_ne).toDyadicGroupoid
      (isDyadicTriangle_repTriangle h₂.isFirstQuadrantRep.mul_ne).toDyadicGroupoid) ↔
      j₁ = j₂ ∧ m₁ = m₂ := by
  have h₁' := h₁; have h₂' := h₂
  rw [isRepRightTriangle_iff] at h₁' h₂'
  obtain ⟨-, -, hj₁_odd, hm₁_odd, hj₁_pos, hjm₁⟩ := h₁'
  obtain ⟨-, -, hj₂_odd, hm₂_odd, hj₂_pos, hjm₂⟩ := h₂'
  have hm₁_pos : 0 < m₁ := lt_of_lt_of_le hj₁_pos hjm₁
  have hm₂_pos : 0 < m₂ := lt_of_lt_of_le hj₂_pos hjm₂
  constructor
  · rintro ⟨φ⟩
    let hT₁ := isDyadicTriangle_repTriangle h₁.isFirstQuadrantRep.mul_ne
    let hT₂ := isDyadicTriangle_repTriangle h₂.isFirstQuadrantRep.mul_ne
    obtain ⟨e, -, he⟩ := DyadicGroupoidEquiv.exists_dyadicAffineEquiv_of_isDyadicPolytope
      two_pos hT₁.isDyadicPolytope hT₂.isDyadicPolytope hT₁.dyadicDim_eq hT₂.dyadicDim_eq φ
    let u₀ : Fin 2 → DyadicRat := ![0, 0]
    let u₁ : Fin 2 → DyadicRat := ![0, (j₁ : DyadicRat)]
    let u₂ : Fin 2 → DyadicRat := ![(m₁ : DyadicRat), 0]
    let w₀ : Fin 2 → DyadicRat := ![0, 0]
    let w₁ : Fin 2 → DyadicRat := ![0, (j₂ : DyadicRat)]
    let w₂ : Fin 2 → DyadicRat := ![(m₂ : DyadicRat), 0]
    have hd₁ : det2 (u₁ - u₀) (u₂ - u₀) ≠ 0 := by
      simpa [u₀, u₁, u₂] using repTriangle_det_ne_zero h₁.isFirstQuadrantRep.mul_ne
    have hd₂ : det2 (w₁ - w₀) (w₂ - w₀) ≠ 0 := by
      simpa [w₀, w₁, w₂] using repTriangle_det_ne_zero h₂.isFirstQuadrantRep.mul_ne
    have he' : e '' dyadicConvHull {u₀, u₁, u₂} = dyadicConvHull {w₀, w₁, w₂} := by
      simpa [repTriangle_def, u₀, u₁, u₂, w₀, w₁, w₂] using he
    have hv_img := affineEquiv_extremePoints_image e hd₁ hd₂ he'
    have hu01 : u₀ ≠ u₁ := by
      simpa [u₀, u₁] using natVec2_ne (a₁ := 0) (a₂ := 0) (Or.inr hj₁_pos.ne)
    have hu02 : u₀ ≠ u₂ := by
      simpa [u₀, u₂] using natVec2_ne (b₁ := 0) (b₂ := 0) (Or.inl hm₁_pos.ne)
    have hu12 : u₁ ≠ u₂ := by
      simpa [u₁, u₂] using natVec2_ne (b₁ := j₁) (b₂ := 0) (Or.inl hm₁_pos.ne)
    have hpairs := three_elem_bijection_pairs e.injective hu01 hu02 hu12 hv_img
    have side_iso : ∀ a b : Fin 2 → DyadicRat,
        Nonempty (DyadicGroupoidEquiv (dyadicConvHullGroupoid {a, b})
          (dyadicConvHullGroupoid {e a, e b})) := fun a b ↦ by
      have himg : e.toAffineMap '' (dyadicConvHullGroupoid {a, b} : Set (Fin 2 → DyadicRat)) =
          (dyadicConvHullGroupoid {e a, e b} : Set (Fin 2 → DyadicRat)) := by
        change e '' dyadicConvHull {a, b} = dyadicConvHull {e a, e b}
        rw [image_dyadicConvHull_of_affineEquiv, Set.image_insert_eq, Set.image_singleton]
      exact ⟨DyadicGroupoidEquiv.ofInjectiveAffineMap e.toAffineMap e.injective himg⟩
    let g₁ := Nat.gcd j₁ m₁; let g₂ := Nat.gcd j₂ m₂
    have hg₁_odd : Odd g₁ := hj₁_odd.of_dvd_nat (Nat.gcd_dvd_left j₁ m₁)
    have hg₁_pos : 0 < g₁ := Nat.gcd_pos_of_pos_left m₁ hj₁_pos
    have hg₂_odd : Odd g₂ := hj₂_odd.of_dvd_nat (Nat.gcd_dvd_left j₂ m₂)
    have hg₂_pos : 0 < g₂ := Nat.gcd_pos_of_pos_left m₂ hj₂_pos
    obtain ⟨φu01⟩ := repRightTriangle_side_left_equiv hj₁_odd hj₁_pos
    obtain ⟨φu02⟩ := repRightTriangle_side_bottom_equiv hm₁_odd hm₁_pos
    obtain ⟨φu12⟩ := repRightTriangle_hypotenuse_equiv (m := m₁) hj₁_odd hj₁_pos
    obtain ⟨φw01⟩ := repRightTriangle_side_left_equiv hj₂_odd hj₂_pos
    obtain ⟨φw02⟩ := repRightTriangle_side_bottom_equiv hm₂_odd hm₂_pos
    obtain ⟨φw12⟩ := repRightTriangle_hypotenuse_equiv (m := m₂) hj₂_odd hj₂_pos
    classical
    let sideType : Set (Fin 2 → DyadicRat) → ℕ := fun S ↦
      if S = {w₀, w₁} then j₂ else if S = {w₀, w₂} then m₂ else g₂
    have hw01 : w₀ ≠ w₁ := by
      simpa [w₀, w₁] using natVec2_ne (a₁ := 0) (a₂ := 0) (Or.inr hj₂_pos.ne)
    have hw02 : w₀ ≠ w₂ := by
      simpa [w₀, w₂] using natVec2_ne (b₁ := 0) (b₂ := 0) (Or.inl hm₂_pos.ne)
    have hw12 : w₁ ≠ w₂ := by
      simpa [w₁, w₂] using natVec2_ne (b₁ := j₂) (b₂ := 0) (Or.inl hm₂_pos.ne)
    have hw01_ne_02 : ({w₀, w₁} : Set _) ≠ {w₀, w₂} := fun h ↦ by
      rcases (by simpa using (h ▸ by simp : w₁ ∈ ({w₀, w₂} : Set _)) : w₁ = w₀ ∨ w₁ = w₂) with
        heq | heq <;> [exact hw01 heq.symm; exact hw12 heq]
    have hw01_ne_12 : ({w₀, w₁} : Set _) ≠ {w₁, w₂} := fun h ↦ by
      rcases (by simpa using (h ▸ by simp : w₀ ∈ ({w₁, w₂} : Set _)) : w₀ = w₁ ∨ w₀ = w₂) with
        heq | heq <;> [exact hw01 heq; exact hw02 heq]
    have hw02_ne_12 : ({w₀, w₂} : Set _) ≠ {w₁, w₂} := fun h ↦ by
      rcases (by simpa using (h ▸ by simp : w₀ ∈ ({w₁, w₂} : Set _)) : w₀ = w₁ ∨ w₀ = w₂) with
        heq | heq <;> [exact hw01 heq; exact hw02 heq]
    have hst_w01 : sideType {w₀, w₁} = j₂ := by simp [sideType]
    have hst_w02 : sideType {w₀, w₂} = m₂ := by simp [sideType, hw01_ne_02.symm]
    have hst_w12 : sideType {w₁, w₂} = g₂ := by simp [sideType, hw01_ne_12.symm, hw02_ne_12.symm]
    have hst_iso : ∀ S ∈ ({{w₀, w₁}, {w₀, w₂}, {w₁, w₂}} : Multiset (Set (Fin 2 → DyadicRat))),
        Odd (sideType S) ∧ 0 < sideType S ∧
          Nonempty (DyadicGroupoidEquiv (dyadicConvHullGroupoid S)
            (dyadicUnitInterval (sideType S))) := by
      intro S hS
      rcases (by simpa using hS : S = {w₀, w₁} ∨ S = {w₀, w₂} ∨ S = {w₁, w₂}) with
        rfl | rfl | rfl
      · rw [hst_w01]; exact ⟨hj₂_odd, hj₂_pos, ⟨φw01⟩⟩
      · rw [hst_w02]; exact ⟨hm₂_odd, hm₂_pos, ⟨φw02⟩⟩
      · rw [hst_w12]; exact ⟨hg₂_odd, hg₂_pos, ⟨φw12⟩⟩
    have side_eq : ∀ (a b : Fin 2 → DyadicRat) (k : ℕ), Odd k → 0 < k →
        Nonempty (DyadicGroupoidEquiv (dyadicConvHullGroupoid {a, b}) (dyadicUnitInterval k)) →
        ({e a, e b} : Set _) ∈ ({{w₀, w₁}, {w₀, w₂}, {w₁, w₂}} : Multiset _) →
        k = sideType {e a, e b} := by
      intro a b k hk_odd hk_pos ⟨φab⟩ hmem
      obtain ⟨hodd, hpos, ⟨ψ⟩⟩ := hst_iso {e a, e b} hmem
      obtain ⟨σ⟩ := side_iso a b
      exact (dyadicUnitInterval_equiv_iff hk_odd hk_pos hodd hpos).mp ⟨(φab.symm.trans σ).trans ψ⟩
    have hj₁_eq := side_eq u₀ u₁ j₁ hj₁_odd hj₁_pos ⟨φu01⟩ (by rw [← hpairs]; simp)
    have hm₁_eq := side_eq u₀ u₂ m₁ hm₁_odd hm₁_pos ⟨φu02⟩ (by rw [← hpairs]; simp)
    have hg₁_eq := side_eq u₁ u₂ g₁ hg₁_odd hg₁_pos ⟨φu12⟩ (by rw [← hpairs]; simp)
    have hmap := congrArg (Multiset.map sideType) hpairs
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      hst_w01, hst_w02, hst_w12, ← hj₁_eq, ← hm₁_eq, ← hg₁_eq] at hmap
    exact (repRightTriangle_boundaryType_multiset_eq_iff hj₁_pos hjm₁ hj₂_pos hjm₂).mp hmap
  · rintro ⟨rfl, rfl⟩; exact ⟨DyadicGroupoidEquiv.refl _⟩

/-! ### Axiality of all vectors in `D^2` and overlap of type (c) with type (b) -/

private lemma clear_denom_vec2 (v : Fin 2 → DyadicRat) :
    ∃ (K : ℕ) (a b : ℤ), (2 : DyadicRat) ^ K • v = ![(a : DyadicRat), b] := by
  have clear1 : ∀ (d : DyadicRat) (z : ℤ) (k K : ℕ), k ≤ K → (d : ℚ) = z / 2 ^ k →
      (2 : DyadicRat) ^ K * d = ((z * 2 ^ (K - k) : ℤ) : DyadicRat) := by
    intro d z k K hk hd; apply Subtype.ext
    have h2 : (2 : ℚ) ^ k ≠ 0 := by positivity
    have hpow : (2 : ℚ) ^ K = (2 : ℚ) ^ k * (2 : ℚ) ^ (K - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hk]
    change (2 : ℚ) ^ K * (d : ℚ) = ((z * 2 ^ (K - k) : ℤ) : ℚ)
    calc (2 : ℚ) ^ K * (d : ℚ)
        = (2 : ℚ) ^ (K - k) * ((2 : ℚ) ^ k * ((z : ℚ) / (2 : ℚ) ^ k)) := by rw [hd, hpow]; ring
      _ = ((z * 2 ^ (K - k) : ℤ) : ℚ) := by rw [mul_div_cancel₀ _ h2]; push_cast; ring
  obtain ⟨z₀, k₀, h₀⟩ := exists_int_div_two_pow (v 0)
  obtain ⟨z₁, k₁, h₁⟩ := exists_int_div_two_pow (v 1)
  let K := max k₀ k₁
  refine ⟨K, z₀ * 2 ^ (K - k₀), z₁ * 2 ^ (K - k₁), ?_⟩
  apply funext; intro idx; fin_cases idx
  · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    exact clear1 (v 0) z₀ k₀ K (le_max_left k₀ k₁) h₀
  · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact clear1 (v 1) z₁ k₁ K (le_max_right k₀ k₁) h₁

private lemma bezout_sl2_int (a b : ℤ) :
    ∃ r s u w : ℤ, r * u + s * w = 1 ∧ -(w : ℤ) * a + u * b = 0 ∧
      (a ≠ 0 ∨ b ≠ 0 → r * a + s * b = (Int.gcd a b : ℤ)) := by
  by_cases hab : a = 0 ∧ b = 0
  · exact ⟨1, 0, 1, 0, by norm_num, by simp [hab.1, hab.2], fun h ↦ absurd hab (by tauto)⟩
  · have hg_pos : 0 < Int.gcd a b := Int.gcd_pos_iff.mpr (by tauto)
    let g : ℤ := Int.gcd a b
    let u : ℤ := a / g; let w : ℤ := b / g
    let r : ℤ := Int.gcdA a b; let s : ℤ := Int.gcdB a b
    have ha : a = g * u := (Int.mul_ediv_cancel' (Int.gcd_dvd_left a b)).symm
    have hb : b = g * w := (Int.mul_ediv_cancel' (Int.gcd_dvd_right a b)).symm
    have hbez : g = a * r + b * s := Int.gcd_eq_gcd_ab a b
    have hru : r * u + s * w = 1 := by
      have hmul : g * (r * u + s * w) = g * 1 := by
        calc g * (r * u + s * w)
            = (g * u) * r + (g * w) * s := by ring
          _ = g * 1 := by rw [← ha, ← hb, ← hbez, mul_one]
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hg_pos.ne') hmul
    refine ⟨r, s, u, w, hru, by rw [ha, hb]; ring, fun _ ↦ ?_⟩
    dsimp [r, s, g] at hbez ⊢; linarith

/-- Every vector $v \in \mathbb{D}^2$ is **axial**: there exists a $\mathbb{D}$-linear
automorphism $L \in \mathrm{GL}(2, \mathbb{D})$ mapping $v$ onto the $x$-axis (`(L v) 1 = 0`). -/
theorem forall_axial_dyadicPlane (v : Fin 2 → DyadicRat) :
    ∃ L : (Fin 2 → DyadicRat) ≃ₗ[DyadicRat] (Fin 2 → DyadicRat), L v 1 = 0 := by
  obtain ⟨K, a, b, hvK⟩ := clear_denom_vec2 v
  obtain ⟨r, s, u, w, hdet_int, hzero_int, -⟩ := bezout_sl2_int a b
  have hdet : IsUnit ((r : DyadicRat) * u - (s : DyadicRat) * (-(w : DyadicRat))) := by
    have hone : (r : DyadicRat) * u - (s : DyadicRat) * (-(w : DyadicRat)) = 1 := by
      have h1 : ((r * u + s * w : ℤ) : DyadicRat) = 1 := by exact_mod_cast hdet_int
      push_cast at h1; linear_combination h1
    rw [hone]; exact isUnit_one
  let L := linEquivOfMat2 (r : DyadicRat) (s : DyadicRat) (-(w : DyadicRat)) (u : DyadicRat) hdet
  refine ⟨L, ?_⟩
  have hsmul : (2 : DyadicRat) ^ K * (L v 1) = 0 := by
    have hL := congrFun (L.map_smul ((2 : DyadicRat) ^ K) v).symm 1
    simp only [Pi.smul_apply, smul_eq_mul] at hL
    rw [hL, hvK]
    change -(w : DyadicRat) * (a : DyadicRat) + (u : DyadicRat) * (b : DyadicRat) = 0
    exact_mod_cast hzero_int
  have h2K_ne : (2 : DyadicRat) ^ K ≠ 0 := fun h0 ↦ by
    have hq : (2 : ℚ) ^ K ≠ 0 := by positivity
    exact hq (congrArg (fun d : DyadicRat ↦ (d : ℚ)) h0)
  exact (mul_eq_zero.mp hsmul).resolve_left h2K_ne

/-- Explicit axiality of the integer points $(10, 25)$, $(15, 9)$, $(15, 25)$, and $(21, 16)$
in $\mathbb{D}^2$. -/
theorem axial_counterexample_points :
    (∃ L : (Fin 2 → DyadicRat) ≃ₗ[DyadicRat] (Fin 2 → DyadicRat), L ![10, 25] 1 = 0) ∧
    (∃ L : (Fin 2 → DyadicRat) ≃ₗ[DyadicRat] (Fin 2 → DyadicRat), L ![15, 9] 1 = 0) ∧
    (∃ L : (Fin 2 → DyadicRat) ≃ₗ[DyadicRat] (Fin 2 → DyadicRat), L ![15, 25] 1 = 0) ∧
    (∃ L : (Fin 2 → DyadicRat) ≃ₗ[DyadicRat] (Fin 2 → DyadicRat), L ![21, 16] 1 = 0) :=
  ⟨forall_axial_dyadicPlane _, forall_axial_dyadicPlane _,
    forall_axial_dyadicPlane _, forall_axial_dyadicPlane _⟩

private lemma isUnit_twoD : IsUnit (2 : DyadicRat) :=
  ⟨⟨2, dyadicHalf, two_mul_dyadicHalf, dyadicHalf_mul_two⟩, rfl⟩

private lemma isUnit_halfD : IsUnit dyadicHalf :=
  ⟨⟨dyadicHalf, 2, dyadicHalf_mul_two, two_mul_dyadicHalf⟩, rfl⟩

private lemma isUnit_neg_oneD : IsUnit (-1 : DyadicRat) :=
  ⟨⟨-1, -1, by norm_num, by norm_num⟩, rfl⟩

private lemma isUnit_eight : IsUnit (8 : DyadicRat) := by
  rw [show (8 : DyadicRat) = 2 ^ 3 by norm_num]; exact isUnit_twoD.pow 3

private lemma isUnit_neg_eight : IsUnit (-8 : DyadicRat) := by
  rw [show (-8 : DyadicRat) = -1 * 8 by norm_num]; exact isUnit_neg_oneD.mul isUnit_eight

private lemma repTriangle_linEquiv_of_mat {i₁ j₁ m₁ n₁ i₂ j₂ m₂ n₂ : ℕ}
    (a b c d : DyadicRat) (hdet : IsUnit (a * d - b * c))
    (heq : ({![a * i₁ + b * j₁, c * i₁ + d * j₁], ![a * m₁ + b * n₁, c * m₁ + d * n₁]} :
      Set (Fin 2 → DyadicRat)) = {![(i₂ : DyadicRat), j₂], ![(m₂ : DyadicRat), n₂]}) :
    ∃ L : (Fin 2 → DyadicRat) ≃ₗ[DyadicRat] (Fin 2 → DyadicRat),
      L ![0, 0] = ![0, 0] ∧ L '' repTriangle i₁ j₁ m₁ n₁ = repTriangle i₂ j₂ m₂ n₂ := by
  let L := linEquivOfMat2 a b c d hdet
  refine ⟨L, by dsimp [L]; rw [linEquivOfMat2_vec]; simp, ?_⟩
  rw [← LinearEquiv.coe_toAffineEquiv, repTriangle_def, repTriangle_def,
    image_dyadicConvHull_of_affineEquiv, Set.image_insert_eq, Set.image_insert_eq,
    Set.image_singleton]
  change dyadicConvHull (insert (affineEquivOfMat2 a b c d hdet ![0, 0])
    {affineEquivOfMat2 a b c d hdet ![(i₁ : DyadicRat), j₁],
     affineEquivOfMat2 a b c d hdet ![(m₁ : DyadicRat), n₁]}) = _
  rw [affineEquivOfMat2_vec, affineEquivOfMat2_vec, affineEquivOfMat2_vec]
  simp only [mul_zero, add_zero, heq]

/-- The parameters $(9, 15, 25, 10)$ satisfy `IsRepOtherTriangle` (including $j \le m$), while
its coordinate transpose $(10, 25, 15, 9)$ satisfies `IsFirstQuadrantRep` with $j > m$. -/
theorem isRepOtherTriangle_9_15_25_10 : IsRepOtherTriangle 9 15 25 10 := by
  rw [isRepOtherTriangle_iff]; decide

/-- The parameters $(10, 25, 15, 9)$ satisfy `IsFirstQuadrantRep`. -/
theorem isFirstQuadrantRep_10_25_15_9 : IsFirstQuadrantRep 10 25 15 9 := by
  rw [isFirstQuadrantRep_iff]; decide

/-- The parameters $(3, 57, 40, 0)$ satisfy `IsRepHatTriangle`. -/
theorem isRepHatTriangle_3_57_40_0 : IsRepHatTriangle 3 57 40 0 := by
  rw [isRepHatTriangle_iff]; decide

/-- The "other" representative triangle $T_{9, 15, 25, 10}$ (`IsRepOtherTriangle 9 15 25 10`) is
mapped onto the hat representative triangle $T_{3, 57, 40, 0}$ (`IsRepHatTriangle 3 57 40 0`) by
a $\mathbb{D}$-linear automorphism of $\mathbb{D}^2$ fixing the origin ($\det = 8 \in
\mathbb{D}^\times$). -/
theorem repTriangle_9_15_25_10_linEquiv_3_57_40_0 :
    ∃ L : (Fin 2 → DyadicRat) ≃ₗ[DyadicRat] (Fin 2 → DyadicRat),
      L ![0, 0] = ![0, 0] ∧ L '' repTriangle 9 15 25 10 = repTriangle 3 57 40 0 :=
  repTriangle_linEquiv_of_mat 2 (-1) (-2) 5
    (by rw [show (2 : DyadicRat) * 5 - (-1) * (-2) = 8 by norm_num]; exact isUnit_eight)
    (by norm_num)

/-- The first-quadrant representative triangle $T_{10, 25, 15, 9}$ is mapped onto the hat
representative triangle $T_{3, 57, 40, 0}$ by a $\mathbb{D}$-linear automorphism of $\mathbb{D}^2$
fixing the origin ($\det = -8 \in \mathbb{D}^\times$). -/
theorem repTriangle_10_25_15_9_linEquiv_3_57_40_0 :
    ∃ L : (Fin 2 → DyadicRat) ≃ₗ[DyadicRat] (Fin 2 → DyadicRat),
      L ![0, 0] = ![0, 0] ∧ L '' repTriangle 10 25 15 9 = repTriangle 3 57 40 0 :=
  repTriangle_linEquiv_of_mat (-1) 2 5 (-2)
    (by rw [show (-1 : DyadicRat) * (-2) - 2 * 5 = -8 by norm_num]; exact isUnit_neg_eight)
    (by norm_num; exact Set.pair_comm _ _)

/-- The parameters $(12, 15, 15, 12)$ satisfy `IsRepOtherTriangle`. -/
theorem isRepOtherTriangle_12_15_15_12 : IsRepOtherTriangle 12 15 15 12 := by
  rw [isRepOtherTriangle_iff]; decide

/-- The parameters $(3, 27, 24, 0)$ satisfy `IsRepHatTriangle`. -/
theorem isRepHatTriangle_3_27_24_0 : IsRepHatTriangle 3 27 24 0 := by
  rw [isRepHatTriangle_iff]; decide

/-- The "other" representative triangle $T_{12, 15, 15, 12}$ (`IsRepOtherTriangle 12 15 15 12`) is
mapped onto the hat representative triangle $T_{3, 27, 24, 0}$ (`IsRepHatTriangle 3 27 24 0`) by a
$\mathbb{D}$-linear automorphism of $\mathbb{D}^2$ fixing the origin ($\det = -8 \in
\mathbb{D}^\times$). -/
theorem repTriangle_12_15_15_12_linEquiv_3_27_24_0 :
    ∃ L : (Fin 2 → DyadicRat) ≃ₗ[DyadicRat] (Fin 2 → DyadicRat),
      L ![0, 0] = ![0, 0] ∧ L '' repTriangle 12 15 15 12 = repTriangle 3 27 24 0 :=
  repTriangle_linEquiv_of_mat (-3) 4 5 (-4)
    (by rw [show (-3 : DyadicRat) * (-4) - 4 * 5 = -8 by norm_num]; exact isUnit_neg_eight)
    (by norm_num; exact Set.pair_comm _ _)

/-! ### Sharp pointed-triangle classification and first-quadrant representatives -/

private lemma zero_eq_vec00 : (0 : Fin 2 → DyadicRat) = ![0, 0] := by
  apply funext; intro k; fin_cases k <;> rfl

private lemma dyadic_eq_int_mul_half_pow (d : DyadicRat) :
    ∃ (p : ℤ) (t : ℕ), d = (p : DyadicRat) * dyadicHalf ^ t := by
  obtain ⟨p, t, hp⟩ := exists_int_div_two_pow d
  refine ⟨p, t, Subtype.ext ?_⟩
  change (d : ℚ) = (p : ℚ) * (dyadicHalf : ℚ) ^ t
  rw [hp, coe_dyadicHalf, one_div, inv_pow, div_eq_mul_inv]

private lemma linEquiv_image_pointed
    (L : (Fin 2 → DyadicRat) ≃ₗ[DyadicRat] (Fin 2 → DyadicRat))
    (v₁ v₂ : Fin 2 → DyadicRat) :
    L '' dyadicConvHull ({0, v₁, v₂} : Set (Fin 2 → DyadicRat)) =
      dyadicConvHull {0, L v₁, L v₂} := by
  rw [← LinearEquiv.coe_toAffineEquiv, image_dyadicConvHull_of_affineEquiv,
    Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
  simp

private lemma step1_axis_norm {v₁ v₂ : Fin 2 → DyadicRat} (hdet : det2 v₁ v₂ ≠ 0) :
    ∃ (L₁ : (Fin 2 → DyadicRat) ≃ₗ[DyadicRat] (Fin 2 → DyadicRat)) (m₀ : ℕ),
      Odd m₀ ∧ 0 < m₀ ∧ L₁ v₂ = ![(m₀ : DyadicRat), 0] ∧ det2 (L₁ v₁) (L₁ v₂) ≠ 0 := by
  obtain ⟨K₂, a₂, b₂, hv₂K⟩ := clear_denom_vec2 v₂
  have hab_ne : a₂ ≠ 0 ∨ b₂ ≠ 0 := by
    by_contra h0; push Not at h0
    have hv₂0 : v₂ = 0 := by
      have hsm : (2 : DyadicRat) ^ K₂ • v₂ = 0 := by
        rw [hv₂K, h0.1, h0.2, Int.cast_zero]; exact zero_eq_vec00.symm
      have h2K : (2 : DyadicRat) ^ K₂ ≠ 0 := (isUnit_twoD.pow K₂).ne_zero
      apply funext; intro k
      exact (mul_eq_zero.mp (congrFun hsm k)).resolve_left h2K
    exact hdet (by rw [hv₂0, det2_apply]; simp)
  obtain ⟨r, s, u, w, hdet_int, hzero_int, hgcd_int⟩ := bezout_sl2_int a₂ b₂
  have hg_pos : 0 < Int.gcd a₂ b₂ := Int.gcd_pos_iff.mpr hab_ne
  let g₂ := Int.gcd a₂ b₂
  have hdetM₁ : IsUnit ((r : DyadicRat) * u - (s : DyadicRat) * (-(w : DyadicRat))) := by
    have hone : (r : DyadicRat) * u - (s : DyadicRat) * (-(w : DyadicRat)) = 1 := by
      have h1 : ((r * u + s * w : ℤ) : DyadicRat) = 1 := by exact_mod_cast hdet_int
      push_cast at h1; linear_combination h1
    rw [hone]; exact isUnit_one
  let M₁ :=
    linEquivOfMat2 (r : DyadicRat) (s : DyadicRat) (-(w : DyadicRat)) (u : DyadicRat) hdetM₁
  let e₂ := g₂.factorization 2; let m₀ := oddPart g₂
  let ux : DyadicRat := (2 : DyadicRat) ^ K₂ * dyadicHalf ^ e₂
  have hux : IsUnit (ux * 1 - 0 * 0) := by
    rw [mul_one, mul_zero, sub_zero]
    exact (isUnit_twoD.pow K₂).mul (isUnit_halfD.pow e₂)
  let L₁ := M₁.trans (linEquivOfMat2 ux 0 0 1 hux)
  refine ⟨L₁, m₀, odd_oddPart hg_pos, oddPart_pos hg_pos, ?_, ?_⟩
  · have hM₁_smul : (2 : DyadicRat) ^ K₂ • M₁ v₂ = ![(g₂ : DyadicRat), 0] := by
      rw [← M₁.map_smul, hv₂K, linEquivOfMat2_vec]
      apply funext; intro k; fin_cases k
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]; exact_mod_cast hgcd_int hab_ne
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; exact_mod_cast hzero_int
    have hg_decomp : (g₂ : DyadicRat) = (2 : DyadicRat) ^ e₂ * (m₀ : DyadicRat) := by
      exact_mod_cast (Nat.ordProj_mul_ordCompl_eq_self g₂ 2).symm
    have hh_pow : dyadicHalf ^ e₂ * (2 : DyadicRat) ^ e₂ = 1 := by
      rw [← mul_pow, dyadicHalf_mul_two, one_pow]
    apply funext; intro k; fin_cases k
    · change ux * (M₁ v₂ 0) + 0 * (M₁ v₂ 1) = (m₀ : DyadicRat)
      have h0 := congrFun hM₁_smul 0
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at h0
      calc ux * M₁ v₂ 0 + 0 * M₁ v₂ 1
          = dyadicHalf ^ e₂ * ((2 : DyadicRat) ^ K₂ * M₁ v₂ 0) := by dsimp [ux]; ring
        _ = dyadicHalf ^ e₂ * ((2 : DyadicRat) ^ e₂ * m₀) := by rw [h0, hg_decomp]
        _ = (m₀ : DyadicRat) := by rw [← mul_assoc, hh_pow, one_mul]
    · change 0 * (M₁ v₂ 0) + 1 * (M₁ v₂ 1) = 0
      have h1 := congrFun hM₁_smul 1
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
      rw [zero_mul, one_mul, (mul_eq_zero.mp h1).resolve_left (isUnit_twoD.pow K₂).ne_zero,
        add_zero]
  · rw [det2_linEquiv_mul]
    exact mul_ne_zero (isUnit_det2_linEquiv L₁).ne_zero hdet

private lemma step2_height_norm {v₁ v₂ : Fin 2 → DyadicRat} (hdet : det2 v₁ v₂ ≠ 0) :
    ∃ (L₂ : (Fin 2 → DyadicRat) ≃ₗ[DyadicRat] (Fin 2 → DyadicRat)) (j m₀ : ℕ),
      Odd j ∧ 0 < j ∧ Odd m₀ ∧ 0 < m₀ ∧
      L₂ v₂ = ![(m₀ : DyadicRat), 0] ∧ (L₂ v₁) 1 = (j : DyadicRat) := by
  obtain ⟨L₁, m₀, hm₀_odd, hm₀_pos, hL₁v₂, hdet₁⟩ := step1_axis_norm hdet
  have hw₁_ne : (L₁ v₁) 1 ≠ 0 := fun h0 ↦ hdet₁ (by rw [det2_apply]; simp [hL₁v₂, h0])
  obtain ⟨z₁, k₁, hz₁⟩ := dyadic_eq_int_mul_half_pow ((L₁ v₁) 1)
  have hz₁_ne : z₁ ≠ 0 := fun h0 ↦ hw₁_ne (by simp [hz₁, h0])
  have hna_pos : 0 < z₁.natAbs := Int.natAbs_pos.mpr hz₁_ne
  let e₁ := z₁.natAbs.factorization 2
  let j := oddPart z₁.natAbs
  let sgn : DyadicRat := if 0 ≤ z₁ then 1 else -1
  have hsgn_unit : IsUnit sgn := by
    dsimp [sgn]; split_ifs; exacts [isUnit_one, isUnit_neg_oneD]
  have hsgn_z : sgn * (z₁ : DyadicRat) = (z₁.natAbs : DyadicRat) := by
    dsimp [sgn]; split_ifs with hnonneg
    · have hZ : z₁ = (z₁.natAbs : ℤ) := (Int.natAbs_of_nonneg hnonneg).symm
      rw [one_mul]; simpa only [Int.cast_natCast] using congrArg (Int.cast (R := DyadicRat)) hZ
    · have hZ : -z₁ = (z₁.natAbs : ℤ) := (Int.ofNat_natAbs_of_nonpos (le_of_not_ge hnonneg)).symm
      have hD := congrArg (Int.cast (R := DyadicRat)) hZ
      simp only [Int.cast_neg, Int.cast_natCast] at hD
      linear_combination hD
  let uy : DyadicRat := sgn * (2 : DyadicRat) ^ k₁ * dyadicHalf ^ e₁
  have huy : IsUnit (1 * uy - 0 * 0) := by
    rw [one_mul, mul_zero, sub_zero]
    exact (hsgn_unit.mul (isUnit_twoD.pow k₁)).mul (isUnit_halfD.pow e₁)
  let M₂ := linEquivOfMat2 1 0 0 uy huy
  let L₂ := L₁.trans M₂
  refine ⟨L₂, j, m₀, odd_oddPart hna_pos, oddPart_pos hna_pos, hm₀_odd, hm₀_pos, ?_, ?_⟩
  · change M₂ (L₁ v₂) = _; rw [hL₁v₂, linEquivOfMat2_vec]; simp
  · change 0 * (L₁ v₁ 0) + uy * (L₁ v₁ 1) = (j : DyadicRat)
    have hpow_k : (2 : DyadicRat) ^ k₁ * dyadicHalf ^ k₁ = 1 := by
      rw [← mul_pow, two_mul_dyadicHalf, one_pow]
    have hpow_e : dyadicHalf ^ e₁ * (2 : DyadicRat) ^ e₁ = 1 := by
      rw [← mul_pow, dyadicHalf_mul_two, one_pow]
    have hna_decomp : (z₁.natAbs : DyadicRat) = (2 : DyadicRat) ^ e₁ * (j : DyadicRat) := by
      exact_mod_cast (Nat.ordProj_mul_ordCompl_eq_self z₁.natAbs 2).symm
    calc 0 * L₁ v₁ 0 + uy * L₁ v₁ 1
        = dyadicHalf ^ e₁ * (sgn * (z₁ : DyadicRat)) *
            ((2 : DyadicRat) ^ k₁ * dyadicHalf ^ k₁) := by rw [hz₁]; dsimp [uy]; ring
      _ = dyadicHalf ^ e₁ * ((2 : DyadicRat) ^ e₁ * j) := by
            rw [hpow_k, mul_one, hsgn_z, hna_decomp]
      _ = (j : DyadicRat) := by rw [← mul_assoc, hpow_e, one_mul]

/-- Every pointed dyadic triangle $\mathrm{conv}_{\mathbb{D}}\{0, v_1, v_2\}$
(`det2 v₁ v₂ ≠ 0`) is mapped by a $\mathbb{D}$-linear automorphism $L \in \mathrm{GL}(2,
\mathbb{D})$ (fixing the origin) onto a representative right triangle `IsRepRightTriangle i j m 0`
or a representative hat triangle `IsRepHatTriangle i j m 0`. -/
theorem pointed_triangle_equiv_right_or_hat {v₁ v₂ : Fin 2 → DyadicRat}
    (hdet : det2 v₁ v₂ ≠ 0) :
    ∃ (L : (Fin 2 → DyadicRat) ≃ₗ[DyadicRat] (Fin 2 → DyadicRat)) (i j m : ℕ),
      L '' dyadicConvHull ({0, v₁, v₂} : Set (Fin 2 → DyadicRat)) = repTriangle i j m 0 ∧
        (IsRepRightTriangle i j m 0 ∨ IsRepHatTriangle i j m 0) := by
  obtain ⟨L₂, j, m₀, hj_odd, hj_pos, hm₀_odd, hm₀_pos, hL₂v₂, hL₂v₁_y⟩ := step2_height_norm hdet
  obtain ⟨p, t, hp_x⟩ := dyadic_eq_int_mul_half_pow ((L₂ v₁) 0)
  have hL₂v₁ : L₂ v₁ = ![(p : DyadicRat) * dyadicHalf ^ t, (j : DyadicRat)] := by
    apply funext; intro k; fin_cases k
    · simpa using hp_x
    · simpa using hL₂v₁_y
  by_cases hp_dvd : (j : ℤ) ∣ p
  · obtain ⟨q, hpq⟩ := hp_dvd
    have hdetS : IsUnit ((1 : DyadicRat) * 1 - (-(q : DyadicRat) * dyadicHalf ^ t) * 0) := by
      rw [mul_one, mul_zero, sub_zero]; exact isUnit_one
    let S₁ := linEquivOfMat2 1 (-(q : DyadicRat) * dyadicHalf ^ t) 0 1 hdetS
    let L₃ := L₂.trans S₁
    have hL₃v₂ : L₃ v₂ = ![(m₀ : DyadicRat), 0] := by
      change S₁ (L₂ v₂) = _; rw [hL₂v₂, linEquivOfMat2_vec]; simp
    have hL₃v₁ : L₃ v₁ = ![0, (j : DyadicRat)] := by
      change S₁ (L₂ v₁) = _; rw [hL₂v₁, linEquivOfMat2_vec, hpq]; push_cast
      apply funext; intro k; fin_cases k
      · simp; ring
      · simp
    rcases le_or_gt j m₀ with hjm | hmj
    · refine ⟨L₃, 0, j, m₀, ?_, Or.inl ⟨rfl, rfl, hj_odd, hm₀_odd, hj_pos, hjm⟩⟩
      rw [linEquiv_image_pointed, hL₃v₁, hL₃v₂, repTriangle_def, zero_eq_vec00]; simp
    · have hswap_unit : IsUnit ((0 : DyadicRat) * 0 - 1 * 1) := by
        rw [show (0 : DyadicRat) * 0 - 1 * 1 = -1 by norm_num]; exact isUnit_neg_oneD
      let S_swap := linEquivOfMat2 0 1 1 0 hswap_unit
      let L₄ := L₃.trans S_swap
      have hL₄v₁ : L₄ v₁ = ![(j : DyadicRat), 0] := by
        change S_swap (L₃ v₁) = _; rw [hL₃v₁, linEquivOfMat2_vec]; simp
      have hL₄v₂ : L₄ v₂ = ![0, (m₀ : DyadicRat)] := by
        change S_swap (L₃ v₂) = _; rw [hL₃v₂, linEquivOfMat2_vec]; simp
      refine ⟨L₄, 0, m₀, j, ?_, Or.inl ⟨rfl, rfl, hm₀_odd, hj_odd, hm₀_pos, hmj.le⟩⟩
      rw [linEquiv_image_pointed, hL₄v₁, hL₄v₂, repTriangle_def, zero_eq_vec00]
      simp only [Nat.cast_zero]
      rw [Set.pair_comm (![(j : DyadicRat), 0]) ![0, (m₀ : DyadicRat)]]
  · have hj_gt1 : 1 < j :=
      lt_of_le_of_ne hj_pos fun hj1 ↦ hp_dvd (hj1 ▸ one_dvd p)
    let s := t + 1 + 4 * j
    have h4j_le : 4 * j ≤ 2 ^ s * m₀ := by
      have hlt : 4 * j < 2 ^ (4 * j) := Nat.lt_two_pow_self
      have hpow_le : 2 ^ (4 * j) ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact le_trans (by omega : 4 * j ≤ 2 ^ s * 1) (Nat.mul_le_mul_left _ hm₀_pos)
    let i₀ : ℤ := (2 : ℤ) ^ (s - t) * p
    let J : ℤ := j
    let r_int : ℤ := (i₀ + J) % (2 * J)
    let q_int : ℤ := (i₀ + J) / (2 * J)
    let c : ℤ := 1 - 2 * q_int
    have hrc_eq : r_int = i₀ + c * J := by
      have hdiv := Int.emod_add_mul_ediv (i₀ + J) (2 * J)
      dsimp [r_int, q_int, c]; linarith
    have hi₀_2 : i₀ = 2 * ((2 : ℤ) ^ (4 * j) * p) := by
      have hst : s - t = 4 * j + 1 := by dsimp [s]; omega
      dsimp [i₀]; rw [hst, pow_succ']; ring
    obtain ⟨k_odd, hk_odd⟩ := id hj_odd
    have hrc_odd :
        r_int = 2 * ((2 : ℤ) ^ (4 * j) * p + k_odd - q_int * (2 * k_odd + 1)) + 1 := by
      have hJ : J = 2 * (k_odd : ℤ) + 1 := by dsimp [J]; omega
      rw [hrc_eq, hi₀_2]; dsimp [c]; rw [hJ]; ring
    have hr_nonneg : 0 ≤ r_int := Int.emod_nonneg _ (by dsimp [J]; omega)
    have hr_lt : r_int < 2 * J := Int.emod_lt_of_pos _ (by dsimp [J]; omega)
    let i : ℕ := r_int.toNat
    have hi_cast : (i : ℤ) = r_int := Int.toNat_of_nonneg hr_nonneg
    have hi_odd : Odd i := Nat.odd_iff.mpr (by omega)
    have hi_pos : 0 < i := by omega
    have h2i_le : 2 * i ≤ 2 ^ s * m₀ := by omega
    have hM₃_unit : IsUnit ((2 : DyadicRat) ^ s * 1 - 0 * 0) := by
      rw [mul_one, mul_zero, sub_zero]; exact isUnit_twoD.pow s
    let M₃ := linEquivOfMat2 ((2 : DyadicRat) ^ s) 0 0 1 hM₃_unit
    have hS₂_unit : IsUnit ((1 : DyadicRat) * 1 - (c : DyadicRat) * 0) := by
      rw [mul_one, mul_zero, sub_zero]; exact isUnit_one
    let S₂ := linEquivOfMat2 1 (c : DyadicRat) 0 1 hS₂_unit
    let L₃ := (L₂.trans M₃).trans S₂
    let m := 2 ^ s * m₀
    have hL₃v₂ : L₃ v₂ = ![(m : DyadicRat), 0] := by
      change S₂ (M₃ (L₂ v₂)) = _; rw [hL₂v₂, linEquivOfMat2_vec, linEquivOfMat2_vec]; simp [m]
    have hL₃v₁ : L₃ v₁ = ![(i : DyadicRat), (j : DyadicRat)] := by
      have hpow_st : (2 : DyadicRat) ^ s * dyadicHalf ^ t = (2 : DyadicRat) ^ (s - t) := by
        have hst : s = (s - t) + t := by dsimp [s]; omega
        conv_lhs => rw [hst, pow_add]
        rw [mul_assoc, ← mul_pow, two_mul_dyadicHalf, one_pow, mul_one]
      have hi_D : (i : DyadicRat) =
          (2 : DyadicRat) ^ (s - t) * (p : DyadicRat) + (c : DyadicRat) * (j : DyadicRat) := by
        have hZ : (i : ℤ) = (2 : ℤ) ^ (s - t) * p + c * (j : ℤ) := hi_cast.trans hrc_eq
        exact_mod_cast hZ
      change S₂ (M₃ (L₂ v₁)) = _; rw [hL₂v₁, linEquivOfMat2_vec, linEquivOfMat2_vec]
      apply funext; intro k; fin_cases k
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, hi_D]
        calc 1 * ((2 : DyadicRat) ^ s * ((p : DyadicRat) * dyadicHalf ^ t) + 0 * (j : DyadicRat)) +
              (c : DyadicRat) * (0 * ((p : DyadicRat) * dyadicHalf ^ t) + 1 * (j : DyadicRat))
            = ((2 : DyadicRat) ^ s * dyadicHalf ^ t) * (p : DyadicRat) +
                (c : DyadicRat) * (j : DyadicRat) := by ring
          _ = (2 : DyadicRat) ^ (s - t) * (p : DyadicRat) +
                (c : DyadicRat) * (j : DyadicRat) := by rw [hpow_st]
      · simp
    have hgcd_ne : Nat.gcd i j ≠ j := fun hgcd ↦ hp_dvd (by
      have hdvdZ : (j : ℤ) ∣ (i : ℤ) :=
        Int.natCast_dvd_natCast.mpr (hgcd ▸ Nat.gcd_dvd_left i j)
      rw [hi_cast, hrc_eq] at hdvdZ
      obtain ⟨u_div, hu_div⟩ := (dvd_add_left (dvd_mul_left (j : ℤ) c)).mp hdvdZ
      have hna_eq : 2 ^ (s - t) * p.natAbs = j * u_div.natAbs := by
        have h := congrArg Int.natAbs hu_div
        simpa [i₀, Int.natAbs_mul, Int.natAbs_pow] using h
      have hcop2 : Nat.Coprime j 2 :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 ↦ by
          obtain ⟨u, rfl⟩ := hj_odd; omega).symm
      have hj_dvd_pna : j ∣ p.natAbs :=
        (hcop2.pow_right (s - t)).dvd_of_dvd_mul_left ⟨u_div.natAbs, hna_eq⟩
      rcases Int.natAbs_eq p with hp_pos | hp_neg
      · rw [hp_pos]; exact Int.natCast_dvd_natCast.mpr hj_dvd_pna
      · rw [hp_neg]; exact (Int.natCast_dvd_natCast.mpr hj_dvd_pna).neg_right)
    refine ⟨L₃, i, j, m, ?_, Or.inr ⟨rfl, hi_pos, h2i_le,
      hi_odd.of_dvd_nat (Nat.gcd_dvd_left i m), hj_odd, hj_gt1, hgcd_ne⟩⟩
    rw [linEquiv_image_pointed, hL₃v₁, hL₃v₂, repTriangle_def, zero_eq_vec00]; simp

/-- Representative right triangles and representative hat triangles are disjoint under
$\mathrm{GL}(2, \mathbb{D})$: no $\mathbb{D}$-linear automorphism of $\mathbb{D}^2$ maps a
representative right triangle $T_{0, j_1, m_1, 0}$ onto a representative hat triangle
$T_{i_2, j_2, m_2, 0}$. -/
theorem not_linEquiv_right_and_hat {j₁ m₁ i₂ j₂ m₂ : ℕ}
    (hR : IsRepRightTriangle 0 j₁ m₁ 0) (hH : IsRepHatTriangle i₂ j₂ m₂ 0)
    (L : (Fin 2 → DyadicRat) ≃ₗ[DyadicRat] (Fin 2 → DyadicRat)) :
    L '' repTriangle 0 j₁ m₁ 0 ≠ repTriangle i₂ j₂ m₂ 0 := by
  intro hL
  have hR' := hR; have hH' := hH
  rw [isRepRightTriangle_iff] at hR'; rw [isRepHatTriangle_iff] at hH'
  obtain ⟨-, -, hj₁_odd, hm₁_odd, hj₁_pos, hjm₁⟩ := hR'
  obtain ⟨-, hi₂_pos, him₂, -, hj₂_odd, hj₂_gt, hgcd_ne⟩ := hH'
  have hm₁_pos : 0 < m₁ := lt_of_lt_of_le hj₁_pos hjm₁
  have hm₂_pos : 0 < m₂ := by omega
  let u₀ : Fin 2 → DyadicRat := ![0, 0]
  let u₁ : Fin 2 → DyadicRat := ![0, (j₁ : DyadicRat)]
  let u₂ : Fin 2 → DyadicRat := ![(m₁ : DyadicRat), 0]
  let w₀ : Fin 2 → DyadicRat := ![0, 0]
  let w₁ : Fin 2 → DyadicRat := ![(i₂ : DyadicRat), (j₂ : DyadicRat)]
  let w₂ : Fin 2 → DyadicRat := ![(m₂ : DyadicRat), 0]
  have hd₁ : det2 (u₁ - u₀) (u₂ - u₀) ≠ 0 := by
    simpa [u₀, u₁, u₂] using repTriangle_det_ne_zero hR.isFirstQuadrantRep.mul_ne
  have hd₂ : det2 (w₁ - w₀) (w₂ - w₀) ≠ 0 := by
    simpa [w₀, w₁, w₂] using repTriangle_det_ne_zero hH.isFirstQuadrantRep.mul_ne
  have hL_aff : L.toAffineEquiv '' dyadicConvHull {u₀, u₁, u₂} =
      dyadicConvHull {w₀, w₁, w₂} := by
    rw [LinearEquiv.coe_toAffineEquiv]
    simpa [repTriangle_def, u₀, u₁, u₂, w₀, w₁, w₂] using hL
  have hv_img := affineEquiv_extremePoints_image L.toAffineEquiv hd₁ hd₂ hL_aff
  have hu01 : u₀ ≠ u₁ := by
    simpa [u₀, u₁] using natVec2_ne (a₁ := 0) (a₂ := 0) (Or.inr hj₁_pos.ne)
  have hu02 : u₀ ≠ u₂ := by
    simpa [u₀, u₂] using natVec2_ne (b₁ := 0) (b₂ := 0) (Or.inl hm₁_pos.ne)
  have hu12 : u₁ ≠ u₂ := by
    simpa [u₁, u₂] using natVec2_ne (b₁ := j₁) (b₂ := 0) (Or.inl hm₁_pos.ne)
  have hL0 : L u₀ = w₀ := by dsimp [u₀, w₀]; rw [← zero_eq_vec00, map_zero]
  have hLu_mem : ∀ u, u ∈ ({u₀, u₁, u₂} : Set _) → u₀ ≠ u → L u = w₁ ∨ L u = w₂ :=
    fun u hu hne ↦ by
      have hm : L.toAffineEquiv u ∈ ({w₀, w₁, w₂} : Set _) := hv_img ▸ ⟨u, hu, rfl⟩
      rcases (by simpa using hm : L u = w₀ ∨ L u = w₁ ∨ L u = w₂) with h | h | h
      · exact absurd (L.injective (hL0.trans h.symm)) hne
      · exact Or.inl h
      · exact Or.inr h
  have hdet_inv := oddPart_det2_invariant_of_affineEquiv L.toAffineEquiv hu01 hu02 hu12 hv_img
    (d₁ := -((j₁ * m₁ : ℕ) : ℤ)) (d₂ := -((j₂ * m₂ : ℕ) : ℤ))
    (by rw [det2_apply]; dsimp [u₀, u₁, u₂]; push_cast; ring)
    (by rw [det2_apply]; dsimp [w₀, w₁, w₂]; push_cast; ring)
  simp only [Int.natAbs_neg, Int.natAbs_natCast, oddPart_mul,
    oddPart_eq_self_of_odd hj₁_odd, oddPart_eq_self_of_odd hm₁_odd,
    oddPart_eq_self_of_odd hj₂_odd] at hdet_inv
  have hgcd_odd : Odd (Nat.gcd i₂ j₂) := hj₂_odd.of_dvd_nat (Nat.gcd_dvd_right i₂ j₂)
  have hprod_gcd : j₁ * m₁ = Nat.gcd i₂ j₂ * oddPart m₂ := by
    rcases hLu_mem u₁ (by simp) hu01 with h1 | h1 <;>
      rcases hLu_mem u₂ (by simp) hu02 with h2 | h2
    · exact absurd (L.injective (h1.trans h2.symm)) hu12
    · have hg1 := oddPart_gcd_invariant_linEquiv L
        (v₀ := 0) (v₁ := j₁) (w₀ := i₂) (w₁ := j₂) (by simpa [u₁, w₁] using h1)
      have hg2 := oddPart_gcd_invariant_linEquiv L
        (v₀ := m₁) (v₁ := 0) (w₀ := m₂) (w₁ := 0) (by simpa [u₂, w₂] using h2)
      simp only [Int.gcd_zero_left, Int.gcd_zero_right, Int.natAbs_natCast,
        Int.gcd_natCast_natCast, oddPart_eq_self_of_odd hj₁_odd,
        oddPart_eq_self_of_odd hm₁_odd, oddPart_eq_self_of_odd hgcd_odd] at hg1 hg2
      rw [hg1, hg2]
    · have hg1 := oddPart_gcd_invariant_linEquiv L
        (v₀ := 0) (v₁ := j₁) (w₀ := m₂) (w₁ := 0) (by simpa [u₁, w₂] using h1)
      have hg2 := oddPart_gcd_invariant_linEquiv L
        (v₀ := m₁) (v₁ := 0) (w₀ := i₂) (w₁ := j₂) (by simpa [u₂, w₁] using h2)
      simp only [Int.gcd_zero_left, Int.gcd_zero_right, Int.natAbs_natCast,
        Int.gcd_natCast_natCast, oddPart_eq_self_of_odd hj₁_odd,
        oddPart_eq_self_of_odd hm₁_odd, oddPart_eq_self_of_odd hgcd_odd] at hg1 hg2
      rw [hg1, hg2, mul_comm]
    · exact absurd (L.injective (h1.trans h2.symm)) hu12
  exact hgcd_ne (Nat.mul_right_cancel (oddPart_pos hm₂_pos) (hprod_gcd.symm.trans hdet_inv))

/-- Sharp two-type pointed-triangle classification: every pointed dyadic triangle
$\mathrm{conv}_{\mathbb{D}}\{0, v_1, v_2\}$ (`det2 v₁ v₂ ≠ 0`) is $\mathrm{GL}(2, \mathbb{D})$-
equivalent (fixing the origin) to either a representative right triangle or a representative hat
triangle, and never to both. -/
theorem pointed_triangle_unique_type_classif {v₁ v₂ : Fin 2 → DyadicRat}
    (hdet : det2 v₁ v₂ ≠ 0) :
    ((∃ (L : (Fin 2 → DyadicRat) ≃ₗ[DyadicRat] (Fin 2 → DyadicRat)) (j m : ℕ),
        IsRepRightTriangle 0 j m 0 ∧
        L '' dyadicConvHull ({0, v₁, v₂} : Set (Fin 2 → DyadicRat)) = repTriangle 0 j m 0) ∨
     (∃ (L : (Fin 2 → DyadicRat) ≃ₗ[DyadicRat] (Fin 2 → DyadicRat)) (i j m : ℕ),
        IsRepHatTriangle i j m 0 ∧
        L '' dyadicConvHull ({0, v₁, v₂} : Set (Fin 2 → DyadicRat)) = repTriangle i j m 0)) ∧
    ¬ ((∃ (L : (Fin 2 → DyadicRat) ≃ₗ[DyadicRat] (Fin 2 → DyadicRat)) (j m : ℕ),
          IsRepRightTriangle 0 j m 0 ∧
          L '' dyadicConvHull ({0, v₁, v₂} : Set (Fin 2 → DyadicRat)) = repTriangle 0 j m 0) ∧
       (∃ (L : (Fin 2 → DyadicRat) ≃ₗ[DyadicRat] (Fin 2 → DyadicRat)) (i j m : ℕ),
          IsRepHatTriangle i j m 0 ∧
          L '' dyadicConvHull ({0, v₁, v₂} : Set (Fin 2 → DyadicRat)) = repTriangle i j m 0)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨L, i, j, m, hL, htype⟩ := pointed_triangle_equiv_right_or_hat hdet
    rcases htype with hR | hH
    · have hi0 : i = 0 := (isRepRightTriangle_iff.mp hR).1
      subst hi0; exact Or.inl ⟨L, j, m, hR, hL⟩
    · exact Or.inr ⟨L, i, j, m, hH, hL⟩
  · rintro ⟨⟨L₁, j₁, m₁, hR, hL₁⟩, ⟨L₂, i₂, j₂, m₂, hH, hL₂⟩⟩
    refine not_linEquiv_right_and_hat hR hH (L₁.symm.trans L₂) ?_
    have hcomp : ((L₁.symm.trans L₂ : _ ≃ₗ[DyadicRat] _) : _ → _) = L₂ ∘ L₁.symm := rfl
    rw [hcomp, Set.image_comp, ← hL₁]
    have hsymm : L₁.symm '' (L₁ '' dyadicConvHull ({0, v₁, v₂} : Set (Fin 2 → DyadicRat))) =
        dyadicConvHull {0, v₁, v₂} := by ext x; simp
    rw [hsymm, hL₂]

/-- Every dyadic triangle $T \subseteq \mathbb{D}^2$ is mapped by a dyadic affine equivalence
$e \in \mathrm{GA}(2, \mathbb{D})$ onto a first-quadrant representative triangle
`repTriangle i j m n` satisfying `IsFirstQuadrantRep i j m n`. -/
theorem firstQuadrant_rep_of_dyadicTriangle {T : Set (Fin 2 → DyadicRat)}
    (hT : IsDyadicTriangle T) :
    ∃ (e : DyadicAffineEquiv 2) (i j m n : ℕ),
      IsFirstQuadrantRep i j m n ∧ e '' T = repTriangle i j m n := by
  obtain ⟨v₀, v₁, v₂, hdet, rfl⟩ := (isDyadicTriangle_iff_exists_det2 T).mp hT
  obtain ⟨L, i, j, m, hL, htype⟩ := pointed_triangle_equiv_right_or_hat hdet
  let e : DyadicAffineEquiv 2 := (translateEquiv2 (-v₀)).trans L.toAffineEquiv
  refine ⟨e, i, j, m, 0,
    htype.elim IsRepRightTriangle.isFirstQuadrantRep IsRepHatTriangle.isFirstQuadrantRep, ?_⟩
  have htr : translateEquiv2 (-v₀) '' dyadicConvHull ({v₀, v₁, v₂} : Set (Fin 2 → DyadicRat)) =
      dyadicConvHull {0, v₁ - v₀, v₂ - v₀} := by
    rw [image_dyadicConvHull_of_affineEquiv, Set.image_insert_eq, Set.image_insert_eq,
      Set.image_singleton]
    have hv : ∀ u : Fin 2 → DyadicRat, translateEquiv2 (-v₀) u = u - v₀ := fun u ↦ by
      rw [translateEquiv2_apply]; abel
    rw [hv, hv, hv, sub_self]
  rw [show e = (translateEquiv2 (-v₀)).trans L.toAffineEquiv from rfl,
    AffineEquiv.coe_trans, Set.image_comp, LinearEquiv.coe_toAffineEquiv, htr, hL]

/-- Every dyadic triangle $T \subseteq \mathbb{D}^2$ is isomorphic as a `DyadicGroupoid` to a
first-quadrant representative triangle `repTriangle i j m n` satisfying
`IsFirstQuadrantRep i j m n`. -/
theorem firstQuadrant_groupoidEquiv_of_dyadicTriangle {T : Set (Fin 2 → DyadicRat)}
    (hT : IsDyadicTriangle T) :
    ∃ i j m n : ℕ, ∃ hrep : IsFirstQuadrantRep i j m n,
      Nonempty (DyadicGroupoidEquiv hT.toDyadicGroupoid
        (isDyadicTriangle_repTriangle hrep.mul_ne).toDyadicGroupoid) := by
  obtain ⟨e, i, j, m, n, hrep, he⟩ := firstQuadrant_rep_of_dyadicTriangle hT
  exact ⟨i, j, m, n, hrep,
    ⟨DyadicGroupoidEquiv.ofInjectiveAffineMap e.toAffineMap e.injective he⟩⟩

/-! ### Explicit vertex-switching affine equivalences -/

/-- The vertex-switching dyadic affine equivalence translating $(i, j)$ to the origin, reflecting
across the $x$-axis, and applying the shear $(x, y) \mapsto (x + y, y)$ (the transpose of the
right-multiplication row-vector matrix $\begin{bmatrix} 1 & 0 \\ 1 & 1 \end{bmatrix}$). -/
noncomputable def vertexSwitchAffineEquiv (i j : ℕ) : DyadicAffineEquiv 2 :=
  have hrefl : IsUnit ((1 : DyadicRat) * (-1) - 0 * 0) := by
    rw [show (1 : DyadicRat) * (-1) - 0 * 0 = -1 by norm_num]; exact isUnit_neg_oneD
  have hshear : IsUnit ((1 : DyadicRat) * 1 - 1 * 0) := by
    rw [mul_one, mul_zero, sub_zero]; exact isUnit_one
  ((translateEquiv2 ![-(i : DyadicRat), -(j : DyadicRat)]).trans
    (affineEquivOfMat2 1 0 0 (-1) hrefl)).trans (affineEquivOfMat2 1 1 0 1 hshear)

/-- Pointwise evaluation of `vertexSwitchAffineEquiv`. -/
@[simp]
theorem vertexSwitchAffineEquiv_apply (i j : ℕ) (v : Fin 2 → DyadicRat) :
    vertexSwitchAffineEquiv i j v =
      ![(v 0 - (i : DyadicRat)) + ((j : DyadicRat) - v 1), (j : DyadicRat) - v 1] := by
  have hv : translateEquiv2 ![-(i : DyadicRat), -(j : DyadicRat)] v =
      ![v 0 - (i : DyadicRat), v 1 - (j : DyadicRat)] := by
    rw [translateEquiv2_apply]
    apply funext; intro k; fin_cases k
    · simp only [Fin.zero_eta, Pi.add_apply, Matrix.cons_val_zero]; ring
    · simp only [Fin.mk_one, Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  dsimp only [vertexSwitchAffineEquiv, AffineEquiv.trans_apply]
  rw [hv, affineEquivOfMat2_vec, affineEquivOfMat2_vec]
  apply funext; intro k; fin_cases k
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]; ring
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; ring

/-- When $i \le j$, $n \le j$, and $n \le m$, `vertexSwitchAffineEquiv i j` maps
`repTriangle i j m n` onto `repTriangle (j - i) j (m - n + (j - i)) (j - n)` with vertices
$A' = (j - i, j)$, $B' = (0, 0)$, and $C' = (m - n + j - i, j - n)$. -/
theorem remark_vertexSwitch_image {i j m n : ℕ} (hij : i ≤ j) (hnj : n ≤ j) (hnm : n ≤ m) :
    vertexSwitchAffineEquiv i j '' repTriangle i j m n =
      repTriangle (j - i) j (m - n + (j - i)) (j - n) := by
  rw [repTriangle_def, repTriangle_def, image_dyadicConvHull_of_affineEquiv,
    Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton,
    vertexSwitchAffineEquiv_apply, vertexSwitchAffineEquiv_apply, vertexSwitchAffineEquiv_apply]
  have hA : (![(0 - (i : DyadicRat)) + ((j : DyadicRat) - 0), (j : DyadicRat) - 0] :
      Fin 2 → DyadicRat) = ![((j - i : ℕ) : DyadicRat), (j : DyadicRat)] := by
    apply funext; intro k; fin_cases k
    · simp [Nat.cast_sub hij]; ring
    · simp
  have hB : (![((i : DyadicRat) - i) + ((j : DyadicRat) - j), (j : DyadicRat) - j] :
      Fin 2 → DyadicRat) = ![0, 0] := by simp
  have hC : (![((m : DyadicRat) - i) + ((j : DyadicRat) - n), (j : DyadicRat) - n] :
      Fin 2 → DyadicRat) =
      ![((m - n + (j - i) : ℕ) : DyadicRat), ((j - n : ℕ) : DyadicRat)] := by
    apply funext; intro k; fin_cases k
    · simp [Nat.cast_add, Nat.cast_sub hnm, Nat.cast_sub hij]; ring
    · simp [Nat.cast_sub hnj]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hA, hB, hC]
  rw [Set.insert_comm (![((j - i : ℕ) : DyadicRat), (j : DyadicRat)]) ![0, 0]]

/-- The parameters $(3, 27, 6, 0)$ satisfy `IsRepHatTriangle`. -/
theorem isRepHatTriangle_3_27_6_0 : IsRepHatTriangle 3 27 6 0 := by
  rw [isRepHatTriangle_iff]; decide

/-- The parameters $(1, 9, 2, 0)$ satisfy `IsRepHatTriangle`. -/
theorem isRepHatTriangle_1_9_2_0 : IsRepHatTriangle 1 9 2 0 := by
  rw [isRepHatTriangle_iff]; decide

/-- Composing `vertexSwitchAffineEquiv 12 15` with the dyadic linear automorphism
$(x, y) \mapsto (x, x - 2y)$ and reflection across the $x$-axis gives an explicit
`DyadicAffineEquiv 2` mapping $T_{12, 15, 15, 12}$ (`IsRepOtherTriangle 12 15 15 12`) onto the
representative hat triangle $T_{3, 27, 6, 0}$ (`IsRepHatTriangle 3 27 6 0`). -/
theorem repTriangle_12_15_15_12_affineEquiv_3_27_6_0 :
    ∃ e : DyadicAffineEquiv 2, e '' repTriangle 12 15 15 12 = repTriangle 3 27 6 0 := by
  have h1 : IsUnit ((1 : DyadicRat) * (-2) - 0 * 1) := by
    rw [show (1 : DyadicRat) * (-2) - 0 * 1 = -1 * 2 by norm_num]
    exact isUnit_neg_oneD.mul isUnit_twoD
  have h2 : IsUnit ((1 : DyadicRat) * (-1) - 0 * 0) := by
    rw [show (1 : DyadicRat) * (-1) - 0 * 0 = -1 by norm_num]; exact isUnit_neg_oneD
  let e := ((vertexSwitchAffineEquiv 12 15).trans (affineEquivOfMat2 1 0 1 (-2) h1)).trans
    (affineEquivOfMat2 1 0 0 (-1) h2)
  refine ⟨e, ?_⟩
  have hsw := remark_vertexSwitch_image (i := 12) (j := 15) (m := 15) (n := 12)
    (by decide) (by decide) (by decide)
  rw [show e = ((vertexSwitchAffineEquiv 12 15).trans (affineEquivOfMat2 1 0 1 (-2) h1)).trans
      (affineEquivOfMat2 1 0 0 (-1) h2) from rfl,
    AffineEquiv.coe_trans, Set.image_comp, AffineEquiv.coe_trans, Set.image_comp, hsw]
  simp only [show 15 - 12 = 3 by rfl, show 3 + 3 = 6 by rfl]
  rw [repTriangle_def, repTriangle_def, image_dyadicConvHull_of_affineEquiv,
    Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton,
    image_dyadicConvHull_of_affineEquiv, Set.image_insert_eq, Set.image_insert_eq,
    Set.image_singleton]
  simp only [Nat.cast_ofNat, Nat.cast_zero, affineEquivOfMat2_vec]
  norm_num

/-- Because $1/3 \notin \mathbb{D}$, $T_{12, 15, 15, 12}$ (and hence $T_{3, 27, 6, 0}$) is **not**
isomorphic as a `DyadicGroupoid` to $T_{1, 9, 2, 0}$ (`oddPart |det| = 81 ≠ 9`). -/
theorem not_dyadicGroupoidEquiv_12_15_15_12_and_1_9_2_0 :
    IsEmpty (DyadicGroupoidEquiv
      (isDyadicTriangle_repTriangle (by decide : 12 * 12 ≠ 15 * 15)).toDyadicGroupoid
      (isDyadicTriangle_repTriangle (by decide : 1 * 0 ≠ 2 * 9)).toDyadicGroupoid) := by
  refine ⟨fun φ ↦ ?_⟩
  let hT₁ := isDyadicTriangle_repTriangle (by decide : 12 * 12 ≠ 15 * 15)
  let hT₂ := isDyadicTriangle_repTriangle (by decide : 1 * 0 ≠ 2 * 9)
  obtain ⟨e, -, he⟩ := DyadicGroupoidEquiv.exists_dyadicAffineEquiv_of_isDyadicPolytope
    two_pos hT₁.isDyadicPolytope hT₂.isDyadicPolytope hT₁.dyadicDim_eq hT₂.dyadicDim_eq φ
  let u₀ : Fin 2 → DyadicRat := ![0, 0]
  let u₁ : Fin 2 → DyadicRat := ![(12 : DyadicRat), (15 : DyadicRat)]
  let u₂ : Fin 2 → DyadicRat := ![(15 : DyadicRat), (12 : DyadicRat)]
  let w₀ : Fin 2 → DyadicRat := ![0, 0]; let w₂ : Fin 2 → DyadicRat := ![(2 : DyadicRat), 0]
  let w₁ : Fin 2 → DyadicRat := ![(1 : DyadicRat), (9 : DyadicRat)]
  have hd₁ : det2 (u₁ - u₀) (u₂ - u₀) ≠ 0 := by
    simpa [u₀, u₁, u₂] using repTriangle_det_ne_zero (i := 12) (j := 15) (m := 15) (n := 12)
      (by decide)
  have hd₂ : det2 (w₁ - w₀) (w₂ - w₀) ≠ 0 := by
    simpa [w₀, w₁, w₂] using
      repTriangle_det_ne_zero (i := 1) (j := 9) (m := 2) (n := 0) (by decide)
  have he' : e '' dyadicConvHull {u₀, u₁, u₂} = dyadicConvHull {w₀, w₁, w₂} := by
    simpa [repTriangle_def, u₀, u₁, u₂, w₀, w₁, w₂] using he
  have hv_img := affineEquiv_extremePoints_image e hd₁ hd₂ he'
  have hu01 : u₀ ≠ u₁ := fun h ↦ by have := congrFun h 0; norm_num [u₀, u₁] at this
  have hu02 : u₀ ≠ u₂ := fun h ↦ by have := congrFun h 0; norm_num [u₀, u₂] at this
  have hu12 : u₁ ≠ u₂ := fun h ↦ by have := congrFun h 0; norm_num [u₁, u₂] at this
  have hodd := oddPart_det2_invariant_of_affineEquiv e hu01 hu02 hu12 hv_img
    (d₁ := -81) (d₂ := -18)
    (by rw [det2_apply]; dsimp [u₀, u₁, u₂]; norm_num)
    (by rw [det2_apply]; dsimp [w₀, w₁, w₂]; norm_num)
  have h81 : oddPart ((-81 : ℤ).natAbs) = 81 := by
    simpa using oddPart_eq_self_of_odd (n := 81) (by decide)
  have h18 : oddPart ((-18 : ℤ).natAbs) = 9 := by
    change oddPart (2 ^ 1 * 9) = 9
    rw [oddPart_two_pow_mul]; exact oddPart_eq_self_of_odd (by decide)
  rw [h81, h18] at hodd
  omega

/-- The parameters $(15, 25, 21, 16)$ satisfy `IsFirstQuadrantRep`, while $(16, 21, 25, 15)$ has
$\gcd(16, 21) = 1$. -/
theorem isFirstQuadrantRep_15_25_21_16 : IsFirstQuadrantRep 15 25 21 16 := by
  rw [isFirstQuadrantRep_iff]; decide

/-- `vertexSwitchAffineEquiv 10 25` maps $T_{10, 25, 15, 9}$ onto $T_{15, 25, 21, 16}$. -/
theorem repTriangle_10_25_15_9_affineEquiv_15_25_21_16 :
    vertexSwitchAffineEquiv 10 25 '' repTriangle 10 25 15 9 = repTriangle 15 25 21 16 := by
  simpa using remark_vertexSwitch_image (i := 10) (j := 25) (m := 15) (n := 9)
    (by decide) (by decide) (by decide)

/-- The parameters $(0, 1, 1, 0)$ witness `IsRepRightTriangle`. -/
theorem isRepRightTriangle_example : IsRepRightTriangle 0 1 1 0 := by
  rw [isRepRightTriangle_iff]; decide

/-- Non-vacuity witness for `pointed_triangle_unique_type_classif` on the concrete pointed
triangle with $v_1 = (0, 1)$ and $v_2 = (1, 0)$ (`det2 v₁ v₂ ≠ 0`): it equals
`repTriangle 0 1 1 0` (`IsRepRightTriangle 0 1 1 0`), witnessing the right-triangle class and
excluding the hat-triangle class. -/
theorem nonvacuity_pointed_triangle_unique_type_classif :
    let v₁ : Fin 2 → DyadicRat := ![0, 1]
    let v₂ : Fin 2 → DyadicRat := ![1, 0]
    det2 v₁ v₂ ≠ 0 ∧
      IsRepRightTriangle 0 1 1 0 ∧
      dyadicConvHull ({0, v₁, v₂} : Set (Fin 2 → DyadicRat)) = repTriangle 0 1 1 0 ∧
      (∃ (L : (Fin 2 → DyadicRat) ≃ₗ[DyadicRat] (Fin 2 → DyadicRat)) (j m : ℕ),
        IsRepRightTriangle 0 j m 0 ∧
        L '' dyadicConvHull ({0, v₁, v₂} : Set (Fin 2 → DyadicRat)) = repTriangle 0 j m 0) ∧
      ¬ (∃ (L : (Fin 2 → DyadicRat) ≃ₗ[DyadicRat] (Fin 2 → DyadicRat)) (i j m : ℕ),
        IsRepHatTriangle i j m 0 ∧
        L '' dyadicConvHull ({0, v₁, v₂} : Set (Fin 2 → DyadicRat)) =
          repTriangle i j m 0) := by
  intro v₁ v₂
  have hdet : det2 v₁ v₂ ≠ 0 := by
    rw [det2_apply]
    simp only [v₁, v₂, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have heq : dyadicConvHull ({0, v₁, v₂} : Set (Fin 2 → DyadicRat)) = repTriangle 0 1 1 0 := by
    rw [repTriangle_def, zero_eq_vec00]
    simp only [Nat.cast_zero, Nat.cast_one, v₁, v₂]
  have hright : ∃ (L : (Fin 2 → DyadicRat) ≃ₗ[DyadicRat] (Fin 2 → DyadicRat)) (j m : ℕ),
      IsRepRightTriangle 0 j m 0 ∧
      L '' dyadicConvHull ({0, v₁, v₂} : Set (Fin 2 → DyadicRat)) = repTriangle 0 j m 0 :=
    ⟨LinearEquiv.refl DyadicRat _, 1, 1, isRepRightTriangle_example, by
      rw [show (LinearEquiv.refl DyadicRat (Fin 2 → DyadicRat) : _ → _) = id from rfl,
        Set.image_id, heq]⟩
  exact ⟨hdet, isRepRightTriangle_example, heq, hright,
    fun hhat ↦ (pointed_triangle_unique_type_classif hdet).2 ⟨hright, hhat⟩⟩

end Papers.arxiv_2403_17028
