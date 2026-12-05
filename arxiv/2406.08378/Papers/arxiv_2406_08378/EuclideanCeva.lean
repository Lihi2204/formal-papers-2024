module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Prince, "The Birational Geometry of
   Ceva's Theorem", arXiv:2406.08378, https://arxiv.org/abs/2406.08378. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Between
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct

import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Analysis.Normed.Affine.Ceva
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Euclidean and Linear-Algebraic Ceva's Theorem

Formalization of Sections 1 and 2 of Thomas Prince, *"The Birational Geometry of Ceva's Theorem"*,
`arXiv:2406.08378`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_08378.cevaPlaneMatrix`, `Papers.arxiv_2406_08378.cevaPlaneMatrix_det`:
  the $3 \times 3$ annihilation matrix for the three planes through the origin in $K^3$ and its
  determinant $d_0 e_0 f_0 - d_1 e_1 f_1$.
* `Papers.arxiv_2406_08378.cevaPlaneA`, `Papers.arxiv_2406_08378.cevaPlaneB`,
  `Papers.arxiv_2406_08378.cevaPlaneC`: the three planes through the origin in $K^3$, their
  annihilation characterizations (`mem_cevaPlaneA_iff`, `mem_cevaPlaneB_iff`, `mem_cevaPlaneC_iff`),
  non-trivial intersection equivalence (`cevaPlanes_inf_ne_bot_iff`), and ratio form
  (`ceva_coords_ratio_iff`).
* `Papers.arxiv_2406_08378.heightOneLift`, `Papers.arxiv_2406_08378.triangleLiftMatrix`,
  `Papers.arxiv_2406_08378.det_triangleLiftMatrix_ne_zero`,
  `Papers.arxiv_2406_08378.triangleLiftMatrix_mulVec_ceva`: the height-one embedding
  $\mathbb{R}^2 \to \mathbb{R}^3$ and affine triangle lift matrix $T$ mapping coordinate planes
  to planar cevians.
* `Papers.arxiv_2406_08378.ceva_segment_concur_iff_line_concur`,
  `Papers.arxiv_2406_08378.ceva_theorem`,
  `Papers.arxiv_2406_08378.ceva_theorem_finTwo`,
  `Papers.arxiv_2406_08378.ceva_signed_lines`: Euclidean Ceva's theorem for interior segments,
  its planar determinant proof via `triangleLiftMatrix`, and its signed-length extension to
  arbitrary cevians along the extended sidelines.
* `Papers.arxiv_2406_08378.ceva_medians_witness`,
  `Papers.arxiv_2406_08378.ceva_nonconcur_witness`: concrete positive and negative planar
  witnesses in $\mathbb{R}^2$.

## Source correspondence

* Section 1 (Introduction — Ceva's theorem and signed-length remark):
  `ceva_affineSegment_concur_iff_line_concur`, `ceva_segment_concur_iff_line_concur`,
  `ceva_theorem_affine`, `ceva_theorem`, `ceva_signed_lines`, `ceva_signed_lines_of_ne_zero`.
* Section 2 (`\label{sec:ceva1}` — Ceva's theorem from linear algebra, `\eqref{eq:Cevacoords}`):
  `cevaPlaneMatrix`, `cevaPlaneMatrix_det`, `cevaPlaneA`, `cevaPlaneB`, `cevaPlaneC`,
  `mem_cevaPlaneA_iff`, `mem_cevaPlaneB_iff`, `mem_cevaPlaneC_iff`, `cevaPlanes_inf_ne_bot_iff`,
  `ceva_coords_ratio_iff`, `heightOneLift`, `triangleLiftMatrix`, `det_triangleLiftMatrix_ne_zero`,
  `triangleLiftMatrix_mulVec_ceva`, `triangleLiftMatrix_map_cevaPlaneA`, `ceva_theorem_finTwo`.
-/

@[expose] public section

open scoped Affine Matrix

namespace Papers.arxiv_2406_08378

/-! ### Section 2: Linear-Algebraic Ceva Matrix and Origin Planes -/

/-- The $3 \times 3$ matrix over a ring $K$ whose rows annihilate the three Ceva planes
through the origin in $K^3$. -/
def cevaPlaneMatrix {K : Type*} [Ring K] (d₀ d₁ e₀ e₁ f₀ f₁ : K) :
    Matrix (Fin 3) (Fin 3) K :=
  Matrix.of ![![0, d₁, -d₀], ![-e₀, 0, e₁], ![-f₁, f₀, 0]]

/-- Definitional unfolding of `cevaPlaneMatrix`. -/
theorem cevaPlaneMatrix_def {K : Type*} [Ring K] (d₀ d₁ e₀ e₁ f₀ f₁ : K) :
    cevaPlaneMatrix d₀ d₁ e₀ e₁ f₀ f₁ =
      Matrix.of ![![0, d₁, -d₀], ![-e₀, 0, e₁], ![-f₁, f₀, 0]] :=
  rfl

/-- Action of `cevaPlaneMatrix` on a vector $v \in K^3$. -/
@[simp, grind =]
theorem cevaPlaneMatrix_mulVec {K : Type*} [CommRing K] (d₀ d₁ e₀ e₁ f₀ f₁ : K)
    (v : Fin 3 → K) :
    (cevaPlaneMatrix d₀ d₁ e₀ e₁ f₀ f₁) *ᵥ v =
      ![d₁ * v 1 - d₀ * v 2, -e₀ * v 0 + e₁ * v 2, -f₁ * v 0 + f₀ * v 1] := by
  ext i
  fin_cases i <;>
    simp [cevaPlaneMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring

/-- The determinant of `cevaPlaneMatrix d₀ d₁ e₀ e₁ f₀ f₁` is $d_0 e_0 f_0 - d_1 e_1 f_1$. -/
theorem cevaPlaneMatrix_det {K : Type*} [CommRing K] (d₀ d₁ e₀ e₁ f₀ f₁ : K) :
    (cevaPlaneMatrix d₀ d₁ e₀ e₁ f₀ f₁).det = d₀ * e₀ * f₀ - d₁ * e₁ * f₁ := by
  simp only [cevaPlaneMatrix, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The plane in $K^3$ through the origin spanned by $(1, 0, 0)$ and $(0, d_0, d_1)$. -/
def cevaPlaneA (K : Type*) [CommRing K] (d₀ d₁ : K) : Submodule K (Fin 3 → K) :=
  Submodule.span K {![1, 0, 0], ![0, d₀, d₁]}

/-- Definitional unfolding of `cevaPlaneA`. -/
theorem cevaPlaneA_def (K : Type*) [CommRing K] (d₀ d₁ : K) :
    cevaPlaneA K d₀ d₁ = Submodule.span K {![1, 0, 0], ![0, d₀, d₁]} :=
  rfl

/-- The plane in $K^3$ through the origin spanned by $(0, 1, 0)$ and $(e_1, 0, e_0)$. -/
def cevaPlaneB (K : Type*) [CommRing K] (e₀ e₁ : K) : Submodule K (Fin 3 → K) :=
  Submodule.span K {![0, 1, 0], ![e₁, 0, e₀]}

/-- Definitional unfolding of `cevaPlaneB`. -/
theorem cevaPlaneB_def (K : Type*) [CommRing K] (e₀ e₁ : K) :
    cevaPlaneB K e₀ e₁ = Submodule.span K {![0, 1, 0], ![e₁, 0, e₀]} :=
  rfl

/-- The plane in $K^3$ through the origin spanned by $(0, 0, 1)$ and $(f_0, f_1, 0)$. -/
def cevaPlaneC (K : Type*) [CommRing K] (f₀ f₁ : K) : Submodule K (Fin 3 → K) :=
  Submodule.span K {![0, 0, 1], ![f₀, f₁, 0]}

/-- Definitional unfolding of `cevaPlaneC`. -/
theorem cevaPlaneC_def (K : Type*) [CommRing K] (f₀ f₁ : K) :
    cevaPlaneC K f₀ f₁ = Submodule.span K {![0, 0, 1], ![f₀, f₁, 0]} :=
  rfl

/-- Coordinate characterization of membership in the span of a coordinate basis vector and a
nonzero vector supported on the complementary two coordinates. -/
private lemma mem_span_two_coord_iff {K : Type*} [Field K] (i₀ i₁ i₂ : Fin 3)
    {c₁ c₂ : K} (hc : (c₁, c₂) ≠ (0, 0)) (u w v : Fin 3 → K)
    (hu0 : u i₀ = 1) (hu1 : u i₁ = 0) (hu2 : u i₂ = 0)
    (hw0 : w i₀ = 0) (hw1 : w i₁ = c₁) (hw2 : w i₂ = c₂)
    (htri : ∀ k : Fin 3, k = i₀ ∨ k = i₁ ∨ k = i₂) :
    v ∈ Submodule.span K {u, w} ↔ c₂ * v i₁ - c₁ * v i₂ = 0 := by
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    simp [hu1, hu2, hw1, hw2]
    ring
  · intro hv
    by_cases hc₁ : c₁ = 0
    · have hc₂ : c₂ ≠ 0 := fun h ↦ hc (Prod.ext hc₁ h)
      refine ⟨v i₀, v i₂ / c₂, funext fun k ↦ ?_⟩
      rcases htri k with hk | hk | hk
      · rw [hk]
        simp [hu0, hw0]
      · rw [hk]
        have hvi₁ : v i₁ = 0 := by
          rw [hc₁, zero_mul, sub_zero, mul_eq_zero] at hv
          exact hv.resolve_left hc₂
        simp [hu1, hw1, hc₁, hvi₁]
      · rw [hk]
        simp [hu2, hw2, div_mul_cancel₀ _ hc₂]
    · refine ⟨v i₀, v i₁ / c₁, funext fun k ↦ ?_⟩
      rcases htri k with hk | hk | hk
      · rw [hk]
        simp [hu0, hw0]
      · rw [hk]
        simp [hu1, hw1, div_mul_cancel₀ _ hc₁]
      · rw [hk]
        have hvi₂ : v i₁ / c₁ * c₂ = v i₂ := by
          rw [div_mul_eq_mul_div, div_eq_iff hc₁]
          linear_combination hv
        simp [hu2, hw2, hvi₂]

/-- When $(d_0, d_1) \ne (0, 0)$, a vector $v \in K^3$ lies in `cevaPlaneA K d₀ d₁` if and only
if it is annihilated by $(0, d_1, -d_0)$. -/
theorem mem_cevaPlaneA_iff {K : Type*} [Field K] {d₀ d₁ : K} (hd : (d₀, d₁) ≠ (0, 0))
    (v : Fin 3 → K) :
    v ∈ cevaPlaneA K d₀ d₁ ↔ ![0, d₁, -d₀] ⬝ᵥ v = 0 := by
  have h := mem_span_two_coord_iff 0 1 2 hd ![1, 0, 0] ![0, d₀, d₁] v
    rfl rfl rfl rfl rfl rfl (fun k ↦ by fin_cases k <;> simp)
  have hdot : ![0, d₁, -d₀] ⬝ᵥ v = d₁ * v 1 - d₀ * v 2 := by
    simp [dotProduct, Fin.sum_univ_three]
    ring
  rw [cevaPlaneA_def, h, hdot]

/-- When $(e_0, e_1) \ne (0, 0)$, a vector $v \in K^3$ lies in `cevaPlaneB K e₀ e₁` if and only
if it is annihilated by $(-e_0, 0, e_1)$. -/
theorem mem_cevaPlaneB_iff {K : Type*} [Field K] {e₀ e₁ : K} (he : (e₀, e₁) ≠ (0, 0))
    (v : Fin 3 → K) :
    v ∈ cevaPlaneB K e₀ e₁ ↔ ![-e₀, 0, e₁] ⬝ᵥ v = 0 := by
  have h := mem_span_two_coord_iff 1 2 0 he ![0, 1, 0] ![e₁, 0, e₀] v
    rfl rfl rfl rfl rfl rfl (fun k ↦ by fin_cases k <;> simp)
  have hdot : ![-e₀, 0, e₁] ⬝ᵥ v = e₁ * v 2 - e₀ * v 0 := by
    simp [dotProduct, Fin.sum_univ_three]
    ring
  rw [cevaPlaneB_def, h, hdot]

/-- When $(f_0, f_1) \ne (0, 0)$, a vector $v \in K^3$ lies in `cevaPlaneC K f₀ f₁` if and only
if it is annihilated by $(-f_1, f_0, 0)$. -/
theorem mem_cevaPlaneC_iff {K : Type*} [Field K] {f₀ f₁ : K} (hf : (f₀, f₁) ≠ (0, 0))
    (v : Fin 3 → K) :
    v ∈ cevaPlaneC K f₀ f₁ ↔ ![-f₁, f₀, 0] ⬝ᵥ v = 0 := by
  have h := mem_span_two_coord_iff 2 0 1 hf ![0, 0, 1] ![f₀, f₁, 0] v
    rfl rfl rfl rfl rfl rfl (fun k ↦ by fin_cases k <;> simp)
  have hdot : ![-f₁, f₀, 0] ⬝ᵥ v = -(f₁ * v 0 - f₀ * v 1) := by
    simp [dotProduct, Fin.sum_univ_three]
    ring
  rw [cevaPlaneC_def, h, hdot, neg_eq_zero]

/-- When $(d_0, d_1), (e_0, e_1), (f_0, f_1)$ are all nonzero pairs, a vector $v \in K^3$ lies in
the common intersection of `cevaPlaneA`, `cevaPlaneB`, and `cevaPlaneC` if and only if
`cevaPlaneMatrix d₀ d₁ e₀ e₁ f₀ f₁ *ᵥ v = 0`. -/
theorem mem_cevaPlanes_inf_iff_mulVec_eq_zero {K : Type*} [Field K] {d₀ d₁ e₀ e₁ f₀ f₁ : K}
    (hd : (d₀, d₁) ≠ (0, 0)) (he : (e₀, e₁) ≠ (0, 0)) (hf : (f₀, f₁) ≠ (0, 0))
    (v : Fin 3 → K) :
    v ∈ cevaPlaneA K d₀ d₁ ⊓ cevaPlaneB K e₀ e₁ ⊓ cevaPlaneC K f₀ f₁ ↔
      (cevaPlaneMatrix d₀ d₁ e₀ e₁ f₀ f₁) *ᵥ v = 0 := by
  simp only [Submodule.mem_inf, mem_cevaPlaneA_iff hd, mem_cevaPlaneB_iff he,
    mem_cevaPlaneC_iff hf, cevaPlaneMatrix_mulVec]
  constructor
  · rintro ⟨⟨hA, hB⟩, hC⟩
    ext i
    fin_cases i
    · simpa [dotProduct, Fin.sum_univ_three, sub_eq_add_neg] using hA
    · simpa [dotProduct, Fin.sum_univ_three, sub_eq_add_neg] using hB
    · simpa [dotProduct, Fin.sum_univ_three, sub_eq_add_neg] using hC
  · intro hv
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simpa [dotProduct, Fin.sum_univ_three, sub_eq_add_neg] using congrFun hv 0
    · simpa [dotProduct, Fin.sum_univ_three, sub_eq_add_neg] using congrFun hv 1
    · simpa [dotProduct, Fin.sum_univ_three, sub_eq_add_neg] using congrFun hv 2

/-- The three Ceva planes through the origin intersect nontrivially if and only if
`cevaPlaneMatrix d₀ d₁ e₀ e₁ f₀ f₁` has vanishing determinant. -/
theorem cevaPlanes_inf_ne_bot_iff_det {K : Type*} [Field K] {d₀ d₁ e₀ e₁ f₀ f₁ : K}
    (hd : (d₀, d₁) ≠ (0, 0)) (he : (e₀, e₁) ≠ (0, 0)) (hf : (f₀, f₁) ≠ (0, 0)) :
    cevaPlaneA K d₀ d₁ ⊓ cevaPlaneB K e₀ e₁ ⊓ cevaPlaneC K f₀ f₁ ≠ ⊥ ↔
      (cevaPlaneMatrix d₀ d₁ e₀ e₁ f₀ f₁).det = 0 := by
  rw [Submodule.ne_bot_iff, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v ↦ ?_
  rw [mem_cevaPlanes_inf_iff_mulVec_eq_zero hd he hf, and_comm]

/-- The three Ceva planes through the origin intersect nontrivially if and only if
$d_0 e_0 f_0 = d_1 e_1 f_1$. -/
theorem cevaPlanes_inf_ne_bot_iff {K : Type*} [Field K] {d₀ d₁ e₀ e₁ f₀ f₁ : K}
    (hd : (d₀, d₁) ≠ (0, 0)) (he : (e₀, e₁) ≠ (0, 0)) (hf : (f₀, f₁) ≠ (0, 0)) :
    cevaPlaneA K d₀ d₁ ⊓ cevaPlaneB K e₀ e₁ ⊓ cevaPlaneC K f₀ f₁ ≠ ⊥ ↔
      d₀ * e₀ * f₀ = d₁ * e₁ * f₁ := by
  rw [cevaPlanes_inf_ne_bot_iff_det hd he hf, cevaPlaneMatrix_det, sub_eq_zero]

/-- Ratio form of the linear-algebraic Ceva condition when $d_1, e_1, f_1 \ne 0$:
$d_0 e_0 f_0 = d_1 e_1 f_1 \iff (d_0 / d_1)(e_0 / e_1)(f_0 / f_1) = 1$. -/
theorem ceva_coords_ratio_iff {K : Type*} [Field K] {d₀ d₁ e₀ e₁ f₀ f₁ : K}
    (hd : d₁ ≠ 0) (he : e₁ ≠ 0) (hf : f₁ ≠ 0) :
    d₀ * e₀ * f₀ = d₁ * e₁ * f₁ ↔ (d₀ / d₁) * (e₀ / e₁) * (f₀ / f₁) = 1 := by
  field_simp

/-! ### Section 2: Height-One Embedding and Affine Triangle Lift -/

/-- The height-one embedding sending a point $p = (x, y) \in \mathbb{R}^2$ to $(x, y, 1) \in
\mathbb{R}^3$. -/
def heightOneLift (p : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ :=
  ![p 0, p 1, 1]

/-- Definitional unfolding of `heightOneLift`. -/
theorem heightOneLift_def (p : EuclideanSpace ℝ (Fin 2)) :
    heightOneLift p = ![p 0, p 1, 1] :=
  rfl

/-- First coordinate of `heightOneLift p`. -/
@[simp, grind =]
theorem heightOneLift_zero (p : EuclideanSpace ℝ (Fin 2)) : heightOneLift p 0 = p 0 :=
  rfl

/-- Second coordinate of `heightOneLift p`. -/
@[simp, grind =]
theorem heightOneLift_one (p : EuclideanSpace ℝ (Fin 2)) : heightOneLift p 1 = p 1 :=
  rfl

/-- Third (height-one) coordinate of `heightOneLift p`. -/
@[simp, grind =]
theorem heightOneLift_two (p : EuclideanSpace ℝ (Fin 2)) : heightOneLift p 2 = 1 :=
  rfl

/-- The height-one embedding `heightOneLift` is injective. -/
theorem heightOneLift_injective : Function.Injective heightOneLift := by
  intro p q hpq
  ext i
  fin_cases i
  · exact congrFun hpq 0
  · exact congrFun hpq 1

/-- The $3 \times 3$ matrix $T$ whose columns are `heightOneLift A`, `heightOneLift B`, and
`heightOneLift C`. -/
def triangleLiftMatrix (A B C : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ ![heightOneLift A, heightOneLift B, heightOneLift C] j i

/-- Definitional unfolding of `triangleLiftMatrix`. -/
theorem triangleLiftMatrix_def (A B C : EuclideanSpace ℝ (Fin 2)) :
    triangleLiftMatrix A B C =
      Matrix.of fun i j ↦ ![heightOneLift A, heightOneLift B, heightOneLift C] j i :=
  rfl

/-- Action of `triangleLiftMatrix A B C` on any coordinate vector $(x_0, x_1, x_2) \in
\mathbb{R}^3$. -/
theorem triangleLiftMatrix_mulVec (A B C : EuclideanSpace ℝ (Fin 2)) (x₀ x₁ x₂ : ℝ) :
    (triangleLiftMatrix A B C) *ᵥ ![x₀, x₁, x₂] =
      x₀ • heightOneLift A + x₁ • heightOneLift B + x₂ • heightOneLift C := by
  ext i
  fin_cases i <;>
    simp [triangleLiftMatrix, heightOneLift, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      mul_comm]

/-- If $A, B, C \in \mathbb{R}^2$ are affinely independent, then `triangleLiftMatrix A B C` has
nonzero determinant. -/
theorem det_triangleLiftMatrix_ne_zero {A B C : EuclideanSpace ℝ (Fin 2)}
    (hABC : AffineIndependent ℝ ![A, B, C]) :
    (triangleLiftMatrix A B C).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hv_eq : v = ![v 0, v 1, v 2] := by
    ext i
    fin_cases i <;> rfl
  rw [hv_eq, triangleLiftMatrix_mulVec] at hv_zero
  have hv_sum : ∑ i : Fin 3, v i = 0 := by
    have h2 := congrFun hv_zero 2
    simpa [Fin.sum_univ_three] using h2
  have hv_wvs : Finset.univ.weightedVSub ![A, B, C] v = 0 := by
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hv_sum 0,
      Finset.weightedVSubOfPoint_apply]
    simp only [vsub_eq_sub, sub_zero, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ext k
    fin_cases k
    · simpa using congrFun hv_zero 0
    · simpa using congrFun hv_zero 1
  have hv_all_zero := (affineIndependent_iff_of_fintype ℝ ![A, B, C]).mp hABC v hv_sum hv_wvs
  exact hv_ne (funext hv_all_zero)

/-- `triangleLiftMatrix A B C` maps $(0, d_0, d_1)$ (with $d_0 + d_1 = 1$) to the height-one
lift of $d_0 B + d_1 C$. -/
theorem triangleLiftMatrix_mulVec_ceva (A B C : EuclideanSpace ℝ (Fin 2))
    {d₀ d₁ : ℝ} (hd : d₀ + d₁ = 1) :
    (triangleLiftMatrix A B C) *ᵥ ![0, d₀, d₁] = heightOneLift (d₀ • B + d₁ • C) := by
  ext i
  fin_cases i
  · simp [triangleLiftMatrix, heightOneLift, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      mul_comm]
  · simp [triangleLiftMatrix, heightOneLift, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      mul_comm]
  · simp [triangleLiftMatrix, heightOneLift, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hd]

/-- `triangleLiftMatrix A B C` maps $(e_1, 0, e_0)$ (with $e_0 + e_1 = 1$) to the height-one
lift of $e_1 A + e_0 C$. -/
theorem triangleLiftMatrix_mulVec_cevaB (A B C : EuclideanSpace ℝ (Fin 2))
    {e₀ e₁ : ℝ} (he : e₀ + e₁ = 1) :
    (triangleLiftMatrix A B C) *ᵥ ![e₁, 0, e₀] = heightOneLift (e₁ • A + e₀ • C) := by
  ext i
  fin_cases i
  · simp [triangleLiftMatrix, heightOneLift, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      mul_comm]
  · simp [triangleLiftMatrix, heightOneLift, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      mul_comm]
  · simp [triangleLiftMatrix, heightOneLift, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      add_comm e₁ e₀, he]

/-- `triangleLiftMatrix A B C` maps $(f_0, f_1, 0)$ (with $f_0 + f_1 = 1$) to the height-one
lift of $f_0 A + f_1 B$. -/
theorem triangleLiftMatrix_mulVec_cevaC (A B C : EuclideanSpace ℝ (Fin 2))
    {f₀ f₁ : ℝ} (hf : f₀ + f₁ = 1) :
    (triangleLiftMatrix A B C) *ᵥ ![f₀, f₁, 0] = heightOneLift (f₀ • A + f₁ • B) := by
  ext i
  fin_cases i
  · simp [triangleLiftMatrix, heightOneLift, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      mul_comm]
  · simp [triangleLiftMatrix, heightOneLift, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      mul_comm]
  · simp [triangleLiftMatrix, heightOneLift, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hf]

/-- `triangleLiftMatrix A B C` maps `cevaPlaneA ℝ d₀ d₁` (with $d_0 + d_1 = 1$) onto the linear
span of `heightOneLift A` and `heightOneLift (d₀ • B + d₁ • C)`. -/
theorem triangleLiftMatrix_map_cevaPlaneA (A B C : EuclideanSpace ℝ (Fin 2))
    {d₀ d₁ : ℝ} (hd : d₀ + d₁ = 1) :
    Submodule.map (triangleLiftMatrix A B C).mulVecLin (cevaPlaneA ℝ d₀ d₁) =
      Submodule.span ℝ {heightOneLift A, heightOneLift (d₀ • B + d₁ • C)} := by
  rw [cevaPlaneA_def, Submodule.map_span, Set.image_insert_eq, Set.image_singleton]
  have hA : (triangleLiftMatrix A B C).mulVecLin ![1, 0, 0] = heightOneLift A := by
    simpa using triangleLiftMatrix_mulVec A B C 1 0 0
  have hD : (triangleLiftMatrix A B C).mulVecLin ![0, d₀, d₁] =
      heightOneLift (d₀ • B + d₁ • C) :=
    triangleLiftMatrix_mulVec_ceva A B C hd
  rw [hA, hD]

/-- `triangleLiftMatrix A B C` maps `cevaPlaneB ℝ e₀ e₁` (with $e_0 + e_1 = 1$) onto the linear
span of `heightOneLift B` and `heightOneLift (e₁ • A + e₀ • C)`. -/
theorem triangleLiftMatrix_map_cevaPlaneB (A B C : EuclideanSpace ℝ (Fin 2))
    {e₀ e₁ : ℝ} (he : e₀ + e₁ = 1) :
    Submodule.map (triangleLiftMatrix A B C).mulVecLin (cevaPlaneB ℝ e₀ e₁) =
      Submodule.span ℝ {heightOneLift B, heightOneLift (e₁ • A + e₀ • C)} := by
  rw [cevaPlaneB_def, Submodule.map_span, Set.image_insert_eq, Set.image_singleton]
  have hB : (triangleLiftMatrix A B C).mulVecLin ![0, 1, 0] = heightOneLift B := by
    simpa using triangleLiftMatrix_mulVec A B C 0 1 0
  have hE : (triangleLiftMatrix A B C).mulVecLin ![e₁, 0, e₀] =
      heightOneLift (e₁ • A + e₀ • C) :=
    triangleLiftMatrix_mulVec_cevaB A B C he
  rw [hB, hE]

/-- `triangleLiftMatrix A B C` maps `cevaPlaneC ℝ f₀ f₁` (with $f_0 + f_1 = 1$) onto the linear
span of `heightOneLift C` and `heightOneLift (f₀ • A + f₁ • B)`. -/
theorem triangleLiftMatrix_map_cevaPlaneC (A B C : EuclideanSpace ℝ (Fin 2))
    {f₀ f₁ : ℝ} (hf : f₀ + f₁ = 1) :
    Submodule.map (triangleLiftMatrix A B C).mulVecLin (cevaPlaneC ℝ f₀ f₁) =
      Submodule.span ℝ {heightOneLift C, heightOneLift (f₀ • A + f₁ • B)} := by
  rw [cevaPlaneC_def, Submodule.map_span, Set.image_insert_eq, Set.image_singleton]
  have hC : (triangleLiftMatrix A B C).mulVecLin ![0, 0, 1] = heightOneLift C := by
    simpa using triangleLiftMatrix_mulVec A B C 0 0 1
  have hF : (triangleLiftMatrix A B C).mulVecLin ![f₀, f₁, 0] =
      heightOneLift (f₀ • A + f₁ • B) :=
    triangleLiftMatrix_mulVec_cevaC A B C hf
  rw [hC, hF]

/-! ### Section 1: Euclidean Ceva's Theorem and Signed-Length Extension -/

/-- Barycentric coordinates of a point on a cevian line `line[ℝ, A, D]`. -/
private lemma lineMap_cevianA_eq_affineCombination {V P : Type*} [AddCommGroup V] [Module ℝ V]
    [AffineSpace V P] (A B C : P) (tD s : ℝ) :
    AffineMap.lineMap A (AffineMap.lineMap B C tD) s =
      Finset.univ.affineCombination ℝ ![A, B, C] ![1 - s, s * (1 - tD), s * tD] := by
  have hA : A = Finset.univ.affineCombination ℝ ![A, B, C] ![1, 0, 0] := by
    change ![A, B, C] 0 = _
    rw [← Finset.univ.affineCombination_piSingle ℝ ![A, B, C] (Finset.mem_univ 0)]
    congr 1
    ext i
    fin_cases i <;> rfl
  have hD : AffineMap.lineMap B C tD =
      Finset.univ.affineCombination ℝ ![A, B, C] ![0, 1 - tD, tD] := by
    change AffineMap.lineMap (![A, B, C] 1) (![A, B, C] 2) tD = _
    rw [← Finset.affineCombination_affineCombinationLineMapWeights Finset.univ ![A, B, C]
      (Finset.mem_univ 1) (Finset.mem_univ 2) tD]
    congr 1
    ext i
    fin_cases i <;> simp
  nth_rw 1 [hA, hD]
  rw [Finset.lineMap_affineCombination]
  congr 1
  ext i
  fin_cases i <;> simp [AffineMap.lineMap_apply_module]

/-- Barycentric coordinates of a point on a cevian line `line[ℝ, B, E]`. -/
private lemma lineMap_cevianB_eq_affineCombination {V P : Type*} [AddCommGroup V] [Module ℝ V]
    [AffineSpace V P] (A B C : P) (tE r : ℝ) :
    AffineMap.lineMap B (AffineMap.lineMap C A tE) r =
      Finset.univ.affineCombination ℝ ![A, B, C] ![r * tE, 1 - r, r * (1 - tE)] := by
  have hB : B = Finset.univ.affineCombination ℝ ![A, B, C] ![0, 1, 0] := by
    change ![A, B, C] 1 = _
    rw [← Finset.univ.affineCombination_piSingle ℝ ![A, B, C] (Finset.mem_univ 1)]
    congr 1
    ext i
    fin_cases i <;> rfl
  have hE : AffineMap.lineMap C A tE =
      Finset.univ.affineCombination ℝ ![A, B, C] ![tE, 0, 1 - tE] := by
    change AffineMap.lineMap (![A, B, C] 2) (![A, B, C] 0) tE = _
    rw [← Finset.affineCombination_affineCombinationLineMapWeights Finset.univ ![A, B, C]
      (Finset.mem_univ 2) (Finset.mem_univ 0) tE]
    congr 1
    ext i
    fin_cases i <;> simp
  nth_rw 1 [hB, hE]
  rw [Finset.lineMap_affineCombination]
  congr 1
  ext i
  fin_cases i <;> simp [AffineMap.lineMap_apply_module]

/-- Barycentric coordinates of a point on a cevian line `line[ℝ, C, F]`. -/
private lemma lineMap_cevianC_eq_affineCombination {V P : Type*} [AddCommGroup V] [Module ℝ V]
    [AffineSpace V P] (A B C : P) (tF u : ℝ) :
    AffineMap.lineMap C (AffineMap.lineMap A B tF) u =
      Finset.univ.affineCombination ℝ ![A, B, C] ![u * (1 - tF), u * tF, 1 - u] := by
  have hC : C = Finset.univ.affineCombination ℝ ![A, B, C] ![0, 0, 1] := by
    change ![A, B, C] 2 = _
    rw [← Finset.univ.affineCombination_piSingle ℝ ![A, B, C] (Finset.mem_univ 2)]
    congr 1
    ext i
    fin_cases i <;> rfl
  have hF : AffineMap.lineMap A B tF =
      Finset.univ.affineCombination ℝ ![A, B, C] ![1 - tF, tF, 0] := by
    change AffineMap.lineMap (![A, B, C] 0) (![A, B, C] 1) tF = _
    rw [← Finset.affineCombination_affineCombinationLineMapWeights Finset.univ ![A, B, C]
      (Finset.mem_univ 0) (Finset.mem_univ 1) tF]
    congr 1
    ext i
    fin_cases i <;> simp
  nth_rw 1 [hC, hF]
  rw [Finset.lineMap_affineCombination]
  congr 1
  ext i
  fin_cases i <;> simp [AffineMap.lineMap_apply_module]

/-- In any Euclidean affine space, if $D, E, F$ lie strictly between the vertices of an affinely
independent triangle $ABC$, then the cevian affine segments $AD, BE, CF$ concur if and only if
the cevian lines $AD, BE, CF$ concur. -/
theorem ceva_affineSegment_concur_iff_line_concur {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] {A B C D E F : P}
    (hABC : AffineIndependent ℝ ![A, B, C]) (hD : Sbtw ℝ B D C) (hE : Sbtw ℝ A E C)
    (hF : Sbtw ℝ A F B) :
    (∃ Q, Q ∈ affineSegment ℝ A D ∧ Q ∈ affineSegment ℝ B E ∧ Q ∈ affineSegment ℝ C F) ↔
      (∃ Q, Q ∈ line[ℝ, A, D] ∧ Q ∈ line[ℝ, B, E] ∧ Q ∈ line[ℝ, C, F]) := by
  constructor
  · rintro ⟨Q, hQAD, hQBE, hQCF⟩
    exact ⟨Q, affineSegment_subset_affineSpan ℝ A D hQAD,
      affineSegment_subset_affineSpan ℝ B E hQBE,
      affineSegment_subset_affineSpan ℝ C F hQCF⟩
  · rintro ⟨Q, hQAD, hQBE, hQCF⟩
    obtain ⟨tD, htD, rfl⟩ := hD.mem_image_Ioo
    obtain ⟨sE, hsE, rfl⟩ := hE.mem_image_Ioo
    obtain ⟨tF, htF, rfl⟩ := hF.mem_image_Ioo
    set tE : ℝ := 1 - sE
    have htE : tE ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hsE.2, sub_lt_self 1 hsE.1⟩
    rw [← AffineMap.lineMap_apply_one_sub C A sE] at hQBE ⊢
    change Q ∈ line[ℝ, B, AffineMap.lineMap C A tE] at hQBE
    change ∃ Q', Q' ∈ affineSegment ℝ A (AffineMap.lineMap B C tD) ∧
      Q' ∈ affineSegment ℝ B (AffineMap.lineMap C A tE) ∧
      Q' ∈ affineSegment ℝ C (AffineMap.lineMap A B tF)
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hQAD hQBE hQCF
    obtain ⟨s, hs⟩ := hQAD
    obtain ⟨r, hr⟩ := hQBE
    obtain ⟨u, hu⟩ := hQCF
    have huniq :=
      (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ ![A, B, C]).mp hABC
    have hsr : ![1 - s, s * (1 - tD), s * tD] = ![r * tE, 1 - r, r * (1 - tE)] := by
      refine huniq _ _ (by simp [Fin.sum_univ_three]; ring)
        (by simp [Fin.sum_univ_three]; ring) ?_
      rw [← lineMap_cevianA_eq_affineCombination, ← lineMap_cevianB_eq_affineCombination, hs, hr]
    have hsu : ![1 - s, s * (1 - tD), s * tD] = ![u * (1 - tF), u * tF, 1 - u] := by
      refine huniq _ _ (by simp [Fin.sum_univ_three]; ring)
        (by simp [Fin.sum_univ_three]; ring) ?_
      rw [← lineMap_cevianA_eq_affineCombination, ← lineMap_cevianC_eq_affineCombination, hs, hu]
    have h0 : 1 - s = r * tE := congrFun hsr 0
    have h1 : s * (1 - tD) = 1 - r := congrFun hsr 1
    have h2 : s * tD = r * (1 - tE) := congrFun hsr 2
    have hu0 : 1 - s = u * (1 - tF) := congrFun hsu 0
    have hu2 : s * tD = 1 - u := congrFun hsu 2
    have hs_pos : 0 < s := by
      by_contra! hs_le
      have hr_pos : 0 < r := by nlinarith [htE.1]
      nlinarith [htD.1, htE.2]
    have hs_lt : s < 1 := by
      by_contra! hs_ge
      have hr_le : r ≤ 0 := by nlinarith [htE.1]
      nlinarith [htD.1, htE.2]
    have hr_pos : 0 < r := by nlinarith [htE.1]
    have hr_lt : r < 1 := by nlinarith [htD.2]
    have hu_pos : 0 < u := by nlinarith [htF.2]
    have hu_lt : u < 1 := by nlinarith [htD.1]
    refine ⟨Q, ⟨s, ⟨hs_pos.le, hs_lt.le⟩, hs⟩, ⟨r, ⟨hr_pos.le, hr_lt.le⟩, hr⟩,
      ⟨u, ⟨hu_pos.le, hu_lt.le⟩, hu⟩⟩

/-- In any real inner product space, if $D, E, F$ lie on the open segments of the sides of an
affinely independent triangle $ABC$, then the cevian segments $AD, BE, CF$ concur if and only if
the cevian lines $AD, BE, CF$ concur. -/
theorem ceva_segment_concur_iff_line_concur {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {A B C D E F : V} (hABC : AffineIndependent ℝ ![A, B, C])
    (hD : D ∈ openSegment ℝ B C) (hE : E ∈ openSegment ℝ A C) (hF : F ∈ openSegment ℝ A B) :
    (∃ Q, Q ∈ segment ℝ A D ∧ Q ∈ segment ℝ B E ∧ Q ∈ segment ℝ C F) ↔
      (∃ Q, Q ∈ line[ℝ, A, D] ∧ Q ∈ line[ℝ, B, E] ∧ Q ∈ line[ℝ, C, F]) := by
  have hBC : B ≠ C := hABC.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  have hAC : A ≠ C := hABC.injective.ne (by decide : (0 : Fin 3) ≠ 2)
  have hAB : A ≠ B := hABC.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have hDs : Sbtw ℝ B D C := sbtw_iff_mem_image_Ioo_and_ne.mpr
    ⟨(openSegment_eq_image_lineMap ℝ B C).symm ▸ hD, hBC⟩
  have hEs : Sbtw ℝ A E C := sbtw_iff_mem_image_Ioo_and_ne.mpr
    ⟨(openSegment_eq_image_lineMap ℝ A C).symm ▸ hE, hAC⟩
  have hFs : Sbtw ℝ A F B := sbtw_iff_mem_image_Ioo_and_ne.mpr
    ⟨(openSegment_eq_image_lineMap ℝ A B).symm ▸ hF, hAB⟩
  simpa only [← affineSegment_eq_segment] using
    ceva_affineSegment_concur_iff_line_concur hABC hDs hEs hFs

/-- Parallelism of the three cevian lines in terms of their barycentric parameters. -/
private lemma cevian_parallel_iff {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] {A B C : P} (hABC : AffineIndependent ℝ ![A, B, C])
    {tD tE tF : ℝ} (htD1 : tD ≠ 1) (htF0 : tF ≠ 0) :
    (line[ℝ, A, AffineMap.lineMap B C tD] ∥ line[ℝ, B, AffineMap.lineMap C A tE] ∧
        line[ℝ, B, AffineMap.lineMap C A tE] ∥ line[ℝ, C, AffineMap.lineMap A B tF]) ↔
      (1 - tE * (1 - tD) = 0 ∧ tF * (1 - tE) = 1) := by
  have hli := (affineIndependent_iff_linearIndependent_vsub ℝ ![A, B, C] 0).mp hABC
  set u : V := B -ᵥ A
  set v : V := C -ᵥ A
  have huv : ∀ c₁ c₂ : ℝ, c₁ • u + c₂ • v = 0 → c₁ = 0 ∧ c₂ = 0 := by
    intro c₁ c₂ hc
    have hsum : ∑ i : {x : Fin 3 // x ≠ 0},
        (fun i : {x : Fin 3 // x ≠ 0} ↦ if i.1 = 1 then c₁ else c₂) i •
          (![A, B, C] i.1 -ᵥ A) = 0 := by
      have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
          {⟨1, by decide⟩, ⟨2, by decide⟩} := by
        ext ⟨x, hx⟩
        fin_cases x
        · exact (hx rfl).elim
        · simp
        · simp
      rw [huniv, Finset.sum_pair (by decide)]
      simpa [u, v] using hc
    have hz := Fintype.linearIndependent_iff.mp hli _ hsum
    exact ⟨by simpa using hz ⟨1, by decide⟩, by simpa using hz ⟨2, by decide⟩⟩
  have hDA : AffineMap.lineMap B C tD -ᵥ A = (1 - tD) • u + tD • v := by
    simp only [u, v, AffineMap.lineMap_apply]
    rw [vadd_vsub_assoc, ← vsub_sub_vsub_cancel_right C B A]
    module
  have hEB : AffineMap.lineMap C A tE -ᵥ B = (-1 : ℝ) • u + (1 - tE) • v := by
    simp only [u, v, AffineMap.lineMap_apply]
    rw [vadd_vsub_assoc, ← neg_vsub_eq_vsub_rev C A, ← vsub_sub_vsub_cancel_right C B A]
    module
  have hFC : AffineMap.lineMap A B tF -ᵥ C = tF • u + (-1 : ℝ) • v := by
    simp only [u, v, AffineMap.lineMap_apply]
    rw [vadd_vsub_assoc, ← neg_vsub_eq_vsub_rev C A]
    module
  rw [AffineSubspace.affineSpan_pair_parallel_iff_exists_unit_smul',
    AffineSubspace.affineSpan_pair_parallel_iff_exists_unit_smul', hDA, hEB, hFC]
  constructor
  · rintro ⟨⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩⟩
    rw [Units.smul_def] at hz₁ hz₂
    have hcomb1 : ((z₁ : ℝ) * (1 - tD) + 1) • u + ((z₁ : ℝ) * tD - (1 - tE)) • v = 0 := by
      rw [← sub_eq_zero.mpr hz₁]
      module
    obtain ⟨hc11, hc12⟩ := huv _ _ hcomb1
    have hcomb2 : (-(z₂ : ℝ) - tF) • u + ((z₂ : ℝ) * (1 - tE) + 1) • v = 0 := by
      rw [← sub_eq_zero.mpr hz₂]
      module
    obtain ⟨hc21, hc22⟩ := huv _ _ hcomb2
    refine ⟨?_, ?_⟩
    · linear_combination tD * hc11 - (1 - tD) * hc12
    · linear_combination -(1 - tE) * hc21 - hc22
  · rintro ⟨hΔ, htFE⟩
    have h1tD : 1 - tD ≠ 0 := sub_ne_zero.mpr htD1.symm
    refine ⟨⟨Units.mk0 (-1 / (1 - tD)) (div_ne_zero (by norm_num) h1tD), ?_⟩,
      ⟨Units.mk0 (-tF) (neg_ne_zero.mpr htF0), ?_⟩⟩
    · have ha : -1 / (1 - tD) * (1 - tD) = -1 := div_mul_cancel₀ _ h1tD
      have hb : -1 / (1 - tD) * tD = 1 - tE := by
        rw [div_mul_eq_mul_div, div_eq_iff h1tD]
        linear_combination -hΔ
      rw [Units.smul_def, Units.val_mk0, smul_add, smul_smul, smul_smul, ha, hb]
    · have ha : -tF * (-1 : ℝ) = tF := by ring
      have hb : -tF * (1 - tE) = -1 := by linear_combination -htFE
      rw [Units.smul_def, Units.val_mk0, smul_add, smul_smul, smul_smul, ha, hb]

/-- Signed-length extension of Ceva's theorem in any Euclidean affine space: for points
$D, E, F$ on the extended sidelines of an affinely independent triangle $ABC$ given by
$D = \mathrm{lineMap}\, B\, C\, t_D$, $E = \mathrm{lineMap}\, C\, A\, t_E$,
$F = \mathrm{lineMap}\, A\, B\, t_F$ with $t_D, t_E, t_F \notin \{0, 1\}$, we have
$\frac{1 - t_D}{t_D} \frac{1 - t_E}{t_E} \frac{1 - t_F}{t_F} = 1$ if and only if either the
three cevian lines $AD, BE, CF$ concur or all three cevian lines are mutually parallel. -/
theorem ceva_signed_lines {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] {A B C : P} (hABC : AffineIndependent ℝ ![A, B, C])
    {tD tE tF : ℝ} (htD0 : tD ≠ 0) (htD1 : tD ≠ 1) (htE0 : tE ≠ 0) (htE1 : tE ≠ 1)
    (htF0 : tF ≠ 0) (htF1 : tF ≠ 1) :
    let D := AffineMap.lineMap B C tD
    let E := AffineMap.lineMap C A tE
    let F := AffineMap.lineMap A B tF
    ((1 - tD) / tD) * ((1 - tE) / tE) * ((1 - tF) / tF) = 1 ↔
      (∃ Q, Q ∈ line[ℝ, A, D] ∧ Q ∈ line[ℝ, B, E] ∧ Q ∈ line[ℝ, C, F]) ∨
        (line[ℝ, A, D] ∥ line[ℝ, B, E] ∧ line[ℝ, B, E] ∥ line[ℝ, C, F]) := by
  intro D E F
  dsimp only [D, E, F]
  have h1tD : 1 - tD ≠ 0 := sub_ne_zero.mpr htD1.symm
  have h1tE : 1 - tE ≠ 0 := sub_ne_zero.mpr htE1.symm
  have h1tF : 1 - tF ≠ 0 := sub_ne_zero.mpr htF1.symm
  have hratio : ((1 - tD) / tD) * ((1 - tE) / tE) * ((1 - tF) / tF) = 1 ↔
      (1 - tD) * (1 - tE) * (1 - tF) = tD * tE * tF := by
    field_simp
  rw [hratio, cevian_parallel_iff hABC htD1 htF0]
  constructor
  · intro hceva
    by_cases hΔ : 1 - tE * (1 - tD) = 0
    · refine Or.inr ⟨hΔ, ?_⟩
      have hmul : tD * (tF * (1 - tE) - 1) = 0 := by
        linear_combination -(1 - tF) * hΔ + hceva
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left htD0)
    · refine Or.inl ?_
      set Δ : ℝ := 1 - tE * (1 - tD)
      set Q : P := Finset.univ.affineCombination ℝ ![A, B, C]
        ![(tD * tE) / Δ, ((1 - tD) * (1 - tE)) / Δ, (tD * (1 - tE)) / Δ]
      refine ⟨Q, ?_, ?_, ?_⟩
      · rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
        refine ⟨(1 - tE) / Δ, ?_⟩
        rw [lineMap_cevianA_eq_affineCombination]
        congr 1
        ext i
        fin_cases i
        · dsimp
          field_simp [Δ]
          dsimp [Δ]
          ring
        · dsimp
          field_simp [Δ]
        · dsimp
          field_simp [Δ]
      · rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
        refine ⟨tD / Δ, ?_⟩
        rw [lineMap_cevianB_eq_affineCombination]
        congr 1
        ext i
        fin_cases i
        · dsimp
          field_simp [Δ]
        · dsimp
          field_simp [Δ]
          dsimp [Δ]
          ring
        · dsimp
          field_simp [Δ]
      · rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
        refine ⟨(tD * tE) / ((1 - tF) * Δ), ?_⟩
        rw [lineMap_cevianC_eq_affineCombination]
        congr 1
        ext i
        fin_cases i
        · dsimp
          field_simp [Δ, h1tF]
        · dsimp
          field_simp [Δ, h1tF]
          linear_combination -hceva
        · dsimp
          field_simp [Δ, h1tF]
          dsimp [Δ]
          linear_combination hceva
  · rintro (⟨Q, hQAD, hQBE, hQCF⟩ | ⟨hΔ, htFE⟩)
    · let t : Affine.Triangle ℝ P := ⟨![A, B, C], hABC⟩
      have hp' : ∀ i : Fin 3, Q ∈ line[ℝ, t.points i,
          AffineMap.lineMap (t.points (i + 1)) (t.points (i + 2)) (![tD, tE, tF] i)] := by
        intro i
        fin_cases i
        · simpa [t] using hQAD
        · simpa [t] using hQBE
        · simpa [t] using hQCF
      have hprod := Affine.Triangle.prod_eq_prod_one_sub_of_mem_line_point_lineMap hp'
      simp only [Fin.prod_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hprod
      exact hprod.symm
    · have hmul : ((1 - tD) * (1 - tE) * (1 - tF) - tD * tE * tF) * (1 - tE) = 0 := by
        linear_combination -tE * hΔ - ((1 - tD) * (1 - tE) + tD * tE) * htFE
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right h1tE)

/-- Non-parallel specialization of `ceva_signed_lines`: when $1 - t_E(1 - t_D) \ne 0$,
$\frac{1 - t_D}{t_D} \frac{1 - t_E}{t_E} \frac{1 - t_F}{t_F} = 1$ if and only if the three
cevian lines $AD, BE, CF$ concur at a single point. -/
theorem ceva_signed_lines_of_ne_zero {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] {A B C : P}
    (hABC : AffineIndependent ℝ ![A, B, C]) {tD tE tF : ℝ}
    (htD0 : tD ≠ 0) (htD1 : tD ≠ 1) (htE0 : tE ≠ 0) (htE1 : tE ≠ 1)
    (htF0 : tF ≠ 0) (htF1 : tF ≠ 1) (hΔ : 1 - tE * (1 - tD) ≠ 0) :
    let D := AffineMap.lineMap B C tD
    let E := AffineMap.lineMap C A tE
    let F := AffineMap.lineMap A B tF
    ((1 - tD) / tD) * ((1 - tE) / tE) * ((1 - tF) / tF) = 1 ↔
      ∃ Q, Q ∈ line[ℝ, A, D] ∧ Q ∈ line[ℝ, B, E] ∧ Q ∈ line[ℝ, C, F] := by
  intro D E F
  refine (ceva_signed_lines hABC htD0 htD1 htE0 htE1 htF0 htF1).trans ?_
  dsimp only [D, E, F]
  rw [cevian_parallel_iff hABC htD1 htF0]
  simp [hΔ]

/-- Distance ratio along a `lineMap` segment for $t \in (0, 1)$. -/
private lemma dist_ratio_lineMap {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] {X Y : P} (hXY : X ≠ Y) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    dist Y (AffineMap.lineMap X Y t) / dist (AffineMap.lineMap X Y t) X = (1 - t) / t := by
  have ht0 : 0 < t := ht.1
  have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
  have hd : dist X Y ≠ 0 := dist_ne_zero.mpr hXY
  have h1 : dist Y (AffineMap.lineMap X Y t) = (1 - t) * dist X Y := by
    rw [dist_comm, dist_lineMap_right, Real.norm_of_nonneg ht1.le]
  have h2 : dist (AffineMap.lineMap X Y t) X = t * dist X Y := by
    rw [dist_comm, dist_left_lineMap, Real.norm_of_nonneg ht0.le]
  rw [h1, h2]
  field_simp

/-- **Ceva's Theorem** in any Euclidean affine space: for an affinely independent triangle $ABC$
and points $D, E, F$ strictly between $B$ and $C$, $A$ and $C$, and $A$ and $B$ respectively,
the cevian affine segments $AD, BE, CF$ concur at a single point if and only if
$\frac{AE}{EC} \cdot \frac{CD}{DB} \cdot \frac{BF}{FA} = 1$. -/
theorem ceva_theorem_affine {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] {A B C D E F : P}
    (hABC : AffineIndependent ℝ ![A, B, C]) (hD : Sbtw ℝ B D C) (hE : Sbtw ℝ A E C)
    (hF : Sbtw ℝ A F B) :
    (∃ Q, Q ∈ affineSegment ℝ A D ∧ Q ∈ affineSegment ℝ B E ∧ Q ∈ affineSegment ℝ C F) ↔
      (dist A E / dist E C) * (dist C D / dist D B) * (dist B F / dist F A) = 1 := by
  rw [ceva_affineSegment_concur_iff_line_concur hABC hD hE hF]
  obtain ⟨tD, htD, rfl⟩ := hD.mem_image_Ioo
  obtain ⟨sE, hsE, rfl⟩ := hE.mem_image_Ioo
  obtain ⟨tF, htF, rfl⟩ := hF.mem_image_Ioo
  set tE : ℝ := 1 - sE
  have htE : tE ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hsE.2, sub_lt_self 1 hsE.1⟩
  rw [← AffineMap.lineMap_apply_one_sub C A sE]
  change (∃ Q, Q ∈ line[ℝ, A, AffineMap.lineMap B C tD] ∧
      Q ∈ line[ℝ, B, AffineMap.lineMap C A tE] ∧
      Q ∈ line[ℝ, C, AffineMap.lineMap A B tF]) ↔
    (dist A (AffineMap.lineMap C A tE) / dist (AffineMap.lineMap C A tE) C) *
      (dist C (AffineMap.lineMap B C tD) / dist (AffineMap.lineMap B C tD) B) *
      (dist B (AffineMap.lineMap A B tF) / dist (AffineMap.lineMap A B tF) A) = 1
  have hBC : B ≠ C := hABC.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  have hCA : C ≠ A := hABC.injective.ne (by decide : (2 : Fin 3) ≠ 0)
  have hAB : A ≠ B := hABC.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have hAE : dist A (AffineMap.lineMap C A tE) / dist (AffineMap.lineMap C A tE) C =
      (1 - tE) / tE := dist_ratio_lineMap hCA htE
  have hCD : dist C (AffineMap.lineMap B C tD) / dist (AffineMap.lineMap B C tD) B =
      (1 - tD) / tD := dist_ratio_lineMap hBC htD
  have hBF : dist B (AffineMap.lineMap A B tF) / dist (AffineMap.lineMap A B tF) A =
      (1 - tF) / tF := dist_ratio_lineMap hAB htF
  rw [hAE, hCD, hBF]
  have hΔ : 1 - tE * (1 - tD) ≠ 0 := by
    have hmul : tE * (1 - tD) < 1 := by nlinarith [htE.1, htE.2, htD.1, htD.2]
    linarith
  have hprod : ((1 - tE) / tE) * ((1 - tD) / tD) * ((1 - tF) / tF) =
      ((1 - tD) / tD) * ((1 - tE) / tE) * ((1 - tF) / tF) := by ring
  rw [hprod]
  exact (ceva_signed_lines_of_ne_zero hABC htD.1.ne' htD.2.ne htE.1.ne' htE.2.ne
    htF.1.ne' htF.2.ne hΔ).symm

/-- **Ceva's Theorem** in any real inner product space: for an affinely independent triangle $ABC$
and points $D \in \mathrm{openSegment}\,\mathbb{R}\, B\, C$,
$E \in \mathrm{openSegment}\,\mathbb{R}\, A\, C$, and
$F \in \mathrm{openSegment}\,\mathbb{R}\, A\, B$, the cevian segments $AD, BE, CF$ concur at a
single point if and only if $\frac{AE}{EC} \cdot \frac{CD}{DB} \cdot \frac{BF}{FA} = 1$. -/
theorem ceva_theorem {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {A B C D E F : V} (hABC : AffineIndependent ℝ ![A, B, C])
    (hD : D ∈ openSegment ℝ B C) (hE : E ∈ openSegment ℝ A C) (hF : F ∈ openSegment ℝ A B) :
    (∃ Q, Q ∈ segment ℝ A D ∧ Q ∈ segment ℝ B E ∧ Q ∈ segment ℝ C F) ↔
      (dist A E / dist E C) * (dist C D / dist D B) * (dist B F / dist F A) = 1 := by
  have hBC : B ≠ C := hABC.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  have hAC : A ≠ C := hABC.injective.ne (by decide : (0 : Fin 3) ≠ 2)
  have hAB : A ≠ B := hABC.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have hDs : Sbtw ℝ B D C := sbtw_iff_mem_image_Ioo_and_ne.mpr
    ⟨(openSegment_eq_image_lineMap ℝ B C).symm ▸ hD, hBC⟩
  have hEs : Sbtw ℝ A E C := sbtw_iff_mem_image_Ioo_and_ne.mpr
    ⟨(openSegment_eq_image_lineMap ℝ A C).symm ▸ hE, hAC⟩
  have hFs : Sbtw ℝ A F B := sbtw_iff_mem_image_Ioo_and_ne.mpr
    ⟨(openSegment_eq_image_lineMap ℝ A B).symm ▸ hF, hAB⟩
  simpa only [← affineSegment_eq_segment] using
    ceva_theorem_affine hABC hDs hEs hFs

/-- Distance ratio for a convex combination $d_0 X + d_1 Y$ with $d_0, d_1 > 0$ and
$d_0 + d_1 = 1$. -/
private lemma dist_ratio_combo {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {X Y : V} (hXY : X ≠ Y) {d₀ d₁ : ℝ} (hd₀ : 0 < d₀) (hd₁ : 0 < d₁) (hd : d₀ + d₁ = 1) :
    dist Y (d₀ • X + d₁ • Y) / dist (d₀ • X + d₁ • Y) X = d₀ / d₁ := by
  have h1 : Y - (d₀ • X + d₁ • Y) = d₀ • (Y - X) := by
    calc Y - (d₀ • X + d₁ • Y)
        = (d₀ + d₁) • Y - (d₀ • X + d₁ • Y) := by rw [hd, one_smul]
      _ = d₀ • (Y - X) := by module
  have h2 : (d₀ • X + d₁ • Y) - X = d₁ • (Y - X) := by
    calc (d₀ • X + d₁ • Y) - X
        = (d₀ • X + d₁ • Y) - (d₀ + d₁) • X := by rw [hd, one_smul]
      _ = d₁ • (Y - X) := by module
  have hne : ‖Y - X‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hXY.symm)
  rw [dist_eq_norm, dist_eq_norm, h1, h2, norm_smul, norm_smul,
    Real.norm_of_nonneg hd₀.le, Real.norm_of_nonneg hd₁.le]
  field_simp

/-- **Planar Ceva's Theorem via Height-One Lifting**: for an affinely independent triangle $ABC$
in $\mathbb{R}^2$ and interior side points $D, E, F$, the cevian segments $AD, BE, CF$ concur
if and only if $\frac{AE}{EC} \cdot \frac{CD}{DB} \cdot \frac{BF}{FA} = 1$, deduced directly via
`triangleLiftMatrix` and `cevaPlanes_inf_ne_bot_iff`. -/
theorem ceva_theorem_finTwo {A B C D E F : EuclideanSpace ℝ (Fin 2)}
    (hABC : AffineIndependent ℝ ![A, B, C]) (hD : D ∈ openSegment ℝ B C)
    (hE : E ∈ openSegment ℝ A C) (hF : F ∈ openSegment ℝ A B) :
    (∃ Q, Q ∈ segment ℝ A D ∧ Q ∈ segment ℝ B E ∧ Q ∈ segment ℝ C F) ↔
      (dist A E / dist E C) * (dist C D / dist D B) * (dist B F / dist F A) = 1 := by
  obtain ⟨d₀, d₁, hd₀, hd₁, hd_sum, rfl⟩ := hD
  obtain ⟨e₁, e₀, he₁, he₀, he_sum', rfl⟩ := hE
  obtain ⟨f₀, f₁, hf₀, hf₁, hf_sum, rfl⟩ := hF
  have he_sum : e₀ + e₁ = 1 := add_comm e₁ e₀ ▸ he_sum'
  have hd_ne : (d₀, d₁) ≠ (0, 0) := fun h ↦ hd₀.ne' (congrArg Prod.fst h)
  have he_ne : (e₀, e₁) ≠ (0, 0) := fun h ↦ he₀.ne' (congrArg Prod.fst h)
  have hf_ne : (f₀, f₁) ≠ (0, 0) := fun h ↦ hf₀.ne' (congrArg Prod.fst h)
  have hBC : B ≠ C := hABC.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  have hAC : A ≠ C := hABC.injective.ne (by decide : (0 : Fin 3) ≠ 2)
  have hAB : A ≠ B := hABC.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have hratio_CD : dist C (d₀ • B + d₁ • C) / dist (d₀ • B + d₁ • C) B = d₀ / d₁ :=
    dist_ratio_combo hBC hd₀ hd₁ hd_sum
  have hratio_AE : dist A (e₁ • A + e₀ • C) / dist (e₁ • A + e₀ • C) C = e₀ / e₁ := by
    rw [add_comm (e₁ • A) (e₀ • C)]
    exact dist_ratio_combo hAC.symm he₀ he₁ he_sum
  have hratio_BF : dist B (f₀ • A + f₁ • B) / dist (f₀ • A + f₁ • B) A = f₀ / f₁ :=
    dist_ratio_combo hAB hf₀ hf₁ hf_sum
  rw [hratio_AE, hratio_CD, hratio_BF, mul_comm (e₀ / e₁) (d₀ / d₁),
    ← ceva_coords_ratio_iff hd₁.ne' he₁.ne' hf₁.ne',
    ← cevaPlanes_inf_ne_bot_iff hd_ne he_ne hf_ne, Submodule.ne_bot_iff]
  have hdet := det_triangleLiftMatrix_ne_zero hABC
  have hinj : Function.Injective (triangleLiftMatrix A B C).mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv0
    exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv0, hv⟩)
  have hlift_combo : ∀ (X Y : EuclideanSpace ℝ (Fin 2)) (a b : ℝ), a + b = 1 →
      a • heightOneLift X + b • heightOneLift Y = heightOneLift (a • X + b • Y) := by
    intro X Y a b hab
    ext i
    fin_cases i <;> simp [heightOneLift, hab]
  constructor
  · rintro ⟨Q, ⟨aA, bA, haA, hbA, habA, hQA⟩, ⟨aB, bB, haB, hbB, habB, hQB⟩,
      ⟨aC, bC, haC, hbC, habC, hQC⟩⟩
    let v : Fin 3 → ℝ := aA • ![1, 0, 0] + bA • ![0, d₀, d₁]
    have hv_mul : (triangleLiftMatrix A B C) *ᵥ v = heightOneLift Q := by
      simp only [v, Matrix.mulVec_add, Matrix.mulVec_smul]
      rw [show ![1, 0, 0] = ![1, 0, (0 : ℝ)] from rfl]
      have h1 : (triangleLiftMatrix A B C) *ᵥ ![1, 0, 0] = heightOneLift A := by
        simpa using triangleLiftMatrix_mulVec A B C 1 0 0
      rw [h1, triangleLiftMatrix_mulVec_ceva A B C hd_sum, hlift_combo A _ aA bA habA, hQA]
    have hvA : v ∈ cevaPlaneA ℝ d₀ d₁ :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have hvB : v ∈ cevaPlaneB ℝ e₀ e₁ := by
      let vB : Fin 3 → ℝ := aB • ![0, 1, 0] + bB • ![e₁, 0, e₀]
      have hvB_mul : (triangleLiftMatrix A B C) *ᵥ vB = heightOneLift Q := by
        simp only [vB, Matrix.mulVec_add, Matrix.mulVec_smul]
        have h1 : (triangleLiftMatrix A B C) *ᵥ ![0, 1, 0] = heightOneLift B := by
          simpa using triangleLiftMatrix_mulVec A B C 0 1 0
        rw [h1, triangleLiftMatrix_mulVec_cevaB A B C he_sum, hlift_combo B _ aB bB habB, hQB]
      have hvvB : v = vB := hinj (hv_mul.trans hvB_mul.symm)
      rw [hvvB]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have hvC : v ∈ cevaPlaneC ℝ f₀ f₁ := by
      let vC : Fin 3 → ℝ := aC • ![0, 0, 1] + bC • ![f₀, f₁, 0]
      have hvC_mul : (triangleLiftMatrix A B C) *ᵥ vC = heightOneLift Q := by
        simp only [vC, Matrix.mulVec_add, Matrix.mulVec_smul]
        have h1 : (triangleLiftMatrix A B C) *ᵥ ![0, 0, 1] = heightOneLift C := by
          simpa using triangleLiftMatrix_mulVec A B C 0 0 1
        rw [h1, triangleLiftMatrix_mulVec_cevaC A B C hf_sum, hlift_combo C _ aC bC habC, hQC]
      have hvvC : v = vC := hinj (hv_mul.trans hvC_mul.symm)
      rw [hvvC]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have hv_ne : v ≠ 0 := by
      intro h0
      have h2 := congrFun hv_mul 2
      simp [h0, Matrix.mulVec_zero] at h2
    exact ⟨v, ⟨⟨hvA, hvB⟩, hvC⟩, hv_ne⟩
  · rintro ⟨v, ⟨⟨hvA, hvB⟩, hvC⟩, hv_ne⟩
    have hA_rel : d₁ * v 1 = d₀ * v 2 := by
      have h := (mem_cevaPlaneA_iff hd_ne v).mp hvA
      simp only [dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, zero_mul,
        Matrix.cons_val_one, Matrix.cons_val, zero_add] at h
      linear_combination h
    have hB_rel : e₀ * v 0 = e₁ * v 2 := by
      have h := (mem_cevaPlaneB_iff he_ne v).mp hvB
      simp only [dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, zero_mul, add_zero, Matrix.cons_val] at h
      linear_combination -h
    have hs_ne : v 0 + v 1 + v 2 ≠ 0 := by
      intro hs0
      have hmul : (d₁ * e₁ + e₀ * d₀ + d₁ * e₀) * v 2 = 0 := by
        calc (d₁ * e₁ + e₀ * d₀ + d₁ * e₀) * v 2
            = d₁ * (e₁ * v 2) + e₀ * (d₀ * v 2) + d₁ * e₀ * v 2 := by ring
          _ = d₁ * (e₀ * v 0) + e₀ * (d₁ * v 1) + d₁ * e₀ * v 2 := by rw [hB_rel, hA_rel]
          _ = d₁ * e₀ * (v 0 + v 1 + v 2) := by ring
          _ = 0 := by rw [hs0, mul_zero]
      have hpos : 0 < d₁ * e₁ + e₀ * d₀ + d₁ * e₀ := by positivity
      have hv2 : v 2 = 0 := (mul_eq_zero.mp hmul).resolve_left hpos.ne'
      have hv1 : v 1 = 0 := by
        rw [hv2, mul_zero, mul_eq_zero] at hA_rel
        exact hA_rel.resolve_left hd₁.ne'
      have hv0 : v 0 = 0 := by
        rw [hv2, mul_zero, mul_eq_zero] at hB_rel
        exact hB_rel.resolve_left he₀.ne'
      exact hv_ne (funext fun i ↦ by fin_cases i <;> assumption)
    set s : ℝ := v 0 + v 1 + v 2
    set w : Fin 3 → ℝ := s⁻¹ • v
    have hw_sum : w 0 + w 1 + w 2 = 1 := by
      simp only [w, Pi.smul_apply, smul_eq_mul]
      field_simp [s]
      rfl
    have hwA : w ∈ cevaPlaneA ℝ d₀ d₁ := Submodule.smul_mem _ _ hvA
    have hwB : w ∈ cevaPlaneB ℝ e₀ e₁ := Submodule.smul_mem _ _ hvB
    have hwC : w ∈ cevaPlaneC ℝ f₀ f₁ := Submodule.smul_mem _ _ hvC
    have hw2_pos : 0 < w 2 := by
      have hA_w : d₁ * w 1 = d₀ * w 2 := by
        simp only [w, Pi.smul_apply, smul_eq_mul]
        linear_combination s⁻¹ * hA_rel
      have hB_w : e₀ * w 0 = e₁ * w 2 := by
        simp only [w, Pi.smul_apply, smul_eq_mul]
        linear_combination s⁻¹ * hB_rel
      have hmul : (d₁ * e₁ + e₀ * d₀ + d₁ * e₀) * w 2 = d₁ * e₀ := by
        calc (d₁ * e₁ + e₀ * d₀ + d₁ * e₀) * w 2
            = d₁ * (e₁ * w 2) + e₀ * (d₀ * w 2) + d₁ * e₀ * w 2 := by ring
          _ = d₁ * (e₀ * w 0) + e₀ * (d₁ * w 1) + d₁ * e₀ * w 2 := by rw [hB_w, hA_w]
          _ = d₁ * e₀ * (w 0 + w 1 + w 2) := by ring
          _ = d₁ * e₀ := by rw [hw_sum, mul_one]
      have hpos1 : 0 < d₁ * e₁ + e₀ * d₀ + d₁ * e₀ := by positivity
      have hpos2 : 0 < d₁ * e₀ := by positivity
      nlinarith
    have hw1_pos : 0 < w 1 := by
      have hA_w : d₁ * w 1 = d₀ * w 2 := by
        simp only [w, Pi.smul_apply, smul_eq_mul]
        linear_combination s⁻¹ * hA_rel
      nlinarith
    have hw0_pos : 0 < w 0 := by
      have hB_w : e₀ * w 0 = e₁ * w 2 := by
        simp only [w, Pi.smul_apply, smul_eq_mul]
        linear_combination s⁻¹ * hB_rel
      nlinarith
    let Tw : Fin 3 → ℝ := (triangleLiftMatrix A B C) *ᵥ w
    let Q : EuclideanSpace ℝ (Fin 2) := !₂[Tw 0, Tw 1]
    have hTw2 : Tw 2 = 1 := by
      have hw_eq : w = ![w 0, w 1, w 2] := by ext i; fin_cases i <;> rfl
      rw [show Tw = (triangleLiftMatrix A B C) *ᵥ w from rfl, hw_eq, triangleLiftMatrix_mulVec]
      simpa using hw_sum
    have hQ_lift : heightOneLift Q = Tw := by
      ext i
      fin_cases i <;> simp [Q, heightOneLift, hTw2]
    refine ⟨Q, ?_, ?_, ?_⟩
    · rw [cevaPlaneA_def, Submodule.mem_span_pair] at hwA
      obtain ⟨a, b, hab_vec⟩ := hwA
      have ha_eq : a = w 0 := by simpa using congrFun hab_vec 0
      have hb_d1 : b * d₁ = w 2 := by simpa using congrFun hab_vec 2
      have ha_pos : 0 < a := ha_eq ▸ hw0_pos
      have hb_pos : 0 < b := by nlinarith
      have hab_sum : a + b = 1 := by
        have h0 : w 0 = a := ha_eq.symm
        have h1 : w 1 = b * d₀ := by simpa using (congrFun hab_vec 1).symm
        have h2 : w 2 = b * d₁ := hb_d1.symm
        calc a + b = a + b * (d₀ + d₁) := by rw [hd_sum, mul_one]
          _ = w 0 + w 1 + w 2 := by rw [h0, h1, h2]; ring
          _ = 1 := hw_sum
      refine ⟨a, b, ha_pos.le, hb_pos.le, hab_sum, heightOneLift_injective (Eq.symm ?_)⟩
      rw [hQ_lift, ← hlift_combo A _ a b hab_sum]
      calc (triangleLiftMatrix A B C) *ᵥ w
          = (triangleLiftMatrix A B C) *ᵥ (a • ![1, 0, 0] + b • ![0, d₀, d₁]) := by rw [hab_vec]
        _ = a • ((triangleLiftMatrix A B C) *ᵥ ![1, 0, 0]) +
              b • ((triangleLiftMatrix A B C) *ᵥ ![0, d₀, d₁]) := by
            rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
        _ = a • heightOneLift A + b • heightOneLift (d₀ • B + d₁ • C) := by
            have h1 : (triangleLiftMatrix A B C) *ᵥ ![1, 0, 0] = heightOneLift A := by
              simpa using triangleLiftMatrix_mulVec A B C 1 0 0
            rw [h1, triangleLiftMatrix_mulVec_ceva A B C hd_sum]
    · rw [cevaPlaneB_def, Submodule.mem_span_pair] at hwB
      obtain ⟨a, b, hab_vec⟩ := hwB
      have ha_eq : a = w 1 := by simpa using congrFun hab_vec 1
      have hb_e0 : b * e₀ = w 2 := by simpa using congrFun hab_vec 2
      have ha_pos : 0 < a := ha_eq ▸ hw1_pos
      have hb_pos : 0 < b := by nlinarith
      have hab_sum : a + b = 1 := by
        have h0 : w 0 = b * e₁ := by simpa using (congrFun hab_vec 0).symm
        have h1 : w 1 = a := ha_eq.symm
        have h2 : w 2 = b * e₀ := hb_e0.symm
        calc a + b = a + b * (e₀ + e₁) := by rw [he_sum, mul_one]
          _ = w 0 + w 1 + w 2 := by rw [h0, h1, h2]; ring
          _ = 1 := hw_sum
      refine ⟨a, b, ha_pos.le, hb_pos.le, hab_sum, heightOneLift_injective (Eq.symm ?_)⟩
      rw [hQ_lift, ← hlift_combo B _ a b hab_sum]
      calc (triangleLiftMatrix A B C) *ᵥ w
          = (triangleLiftMatrix A B C) *ᵥ (a • ![0, 1, 0] + b • ![e₁, 0, e₀]) := by rw [hab_vec]
        _ = a • ((triangleLiftMatrix A B C) *ᵥ ![0, 1, 0]) +
              b • ((triangleLiftMatrix A B C) *ᵥ ![e₁, 0, e₀]) := by
            rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
        _ = a • heightOneLift B + b • heightOneLift (e₁ • A + e₀ • C) := by
            have h1 : (triangleLiftMatrix A B C) *ᵥ ![0, 1, 0] = heightOneLift B := by
              simpa using triangleLiftMatrix_mulVec A B C 0 1 0
            rw [h1, triangleLiftMatrix_mulVec_cevaB A B C he_sum]
    · rw [cevaPlaneC_def, Submodule.mem_span_pair] at hwC
      obtain ⟨a, b, hab_vec⟩ := hwC
      have ha_eq : a = w 2 := by simpa using congrFun hab_vec 2
      have hb_f0 : b * f₀ = w 0 := by simpa using congrFun hab_vec 0
      have ha_pos : 0 < a := ha_eq ▸ hw2_pos
      have hb_pos : 0 < b := by nlinarith
      have hab_sum : a + b = 1 := by
        have h0 : w 0 = b * f₀ := hb_f0.symm
        have h1 : w 1 = b * f₁ := by simpa using (congrFun hab_vec 1).symm
        have h2 : w 2 = a := ha_eq.symm
        calc a + b = a + b * (f₀ + f₁) := by rw [hf_sum, mul_one]
          _ = w 0 + w 1 + w 2 := by rw [h0, h1, h2]; ring
          _ = 1 := hw_sum
      refine ⟨a, b, ha_pos.le, hb_pos.le, hab_sum, heightOneLift_injective (Eq.symm ?_)⟩
      rw [hQ_lift, ← hlift_combo C _ a b hab_sum]
      calc (triangleLiftMatrix A B C) *ᵥ w
          = (triangleLiftMatrix A B C) *ᵥ (a • ![0, 0, 1] + b • ![f₀, f₁, 0]) := by rw [hab_vec]
        _ = a • ((triangleLiftMatrix A B C) *ᵥ ![0, 0, 1]) +
              b • ((triangleLiftMatrix A B C) *ᵥ ![f₀, f₁, 0]) := by
            rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
        _ = a • heightOneLift C + b • heightOneLift (f₀ • A + f₁ • B) := by
            have h1 : (triangleLiftMatrix A B C) *ᵥ ![0, 0, 1] = heightOneLift C := by
              simpa using triangleLiftMatrix_mulVec A B C 0 0 1
            rw [h1, triangleLiftMatrix_mulVec_cevaC A B C hf_sum]

/-! ### Section 1 & 2: Concrete Planar Witnesses -/

/-- Helper establishing affine independence of three points in $\mathbb{R}^2$ from the
nonvanishing of `triangleLiftMatrix A B C`. -/
theorem affineIndependent_of_det_triangleLiftMatrix_ne_zero {A B C : EuclideanSpace ℝ (Fin 2)}
    (hdet : (triangleLiftMatrix A B C).det ≠ 0) :
    AffineIndependent ℝ ![A, B, C] := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw_sum hw_wvs
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw_sum 0,
    Finset.weightedVSubOfPoint_apply] at hw_wvs
  simp only [vsub_eq_sub, sub_zero, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at hw_wvs
  have hmul : (triangleLiftMatrix A B C) *ᵥ w = 0 := by
    have hw_eq : w = ![w 0, w 1, w 2] := by ext i; fin_cases i <;> rfl
    rw [hw_eq, triangleLiftMatrix_mulVec]
    ext i
    fin_cases i
    · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hw_wvs
    · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hw_wvs
    · simpa [Fin.sum_univ_three] using hw_sum
  have hw0 : w = 0 := by
    by_contra hw_ne
    exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw_ne, hmul⟩)
  intro i
  rw [hw0, Pi.zero_apply]

/-- Euclidean distance formula in $\mathbb{R}^2$. -/
private lemma dist_finTwo_eq (x₁ y₁ x₂ y₂ : ℝ) :
    dist (!₂[x₁, y₁] : EuclideanSpace ℝ (Fin 2)) !₂[x₂, y₂] =
      √((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

/-- Positive planar witness: for the non-degenerate right triangle $A = (0, 0)$, $B = (2, 0)$,
$C = (0, 2)$ in $\mathbb{R}^2$, the three medians to the side midpoints $D = (1, 1)$,
$E = (0, 1)$, $F = (1, 0)$ concur at a single point. -/
theorem ceva_medians_witness :
    let A : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let B : EuclideanSpace ℝ (Fin 2) := !₂[2, 0]
    let C : EuclideanSpace ℝ (Fin 2) := !₂[0, 2]
    let D : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    let E : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    let F : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    ∃ Q, Q ∈ segment ℝ A D ∧ Q ∈ segment ℝ B E ∧ Q ∈ segment ℝ C F := by
  intro A B C D E F
  have hdet : (triangleLiftMatrix A B C).det ≠ 0 := by
    simp only [triangleLiftMatrix, heightOneLift, Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one,
      Matrix.cons_val, A, B, C]
    norm_num
  have hABC : AffineIndependent ℝ ![A, B, C] :=
    affineIndependent_of_det_triangleLiftMatrix_ne_zero hdet
  have hD : D ∈ openSegment ℝ B C := ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
    ext i; fin_cases i <;> simp [B, C, D]⟩
  have hE : E ∈ openSegment ℝ A C := ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
    ext i; fin_cases i <;> simp [A, C, E]⟩
  have hF : F ∈ openSegment ℝ A B := ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
    ext i; fin_cases i <;> simp [A, B, F]⟩
  rw [ceva_theorem_finTwo hABC hD hE hF]
  have hAE : dist A E = 1 := by rw [dist_finTwo_eq]; norm_num
  have hEC : dist E C = 1 := by rw [dist_finTwo_eq]; norm_num
  have hCD : dist C D = √2 := by rw [dist_finTwo_eq]; norm_num
  have hDB : dist D B = √2 := by rw [dist_finTwo_eq]; norm_num
  have hBF : dist B F = 1 := by rw [dist_finTwo_eq]; norm_num
  have hFA : dist F A = 1 := by rw [dist_finTwo_eq]; norm_num
  rw [hAE, hEC, hCD, hDB, hBF, hFA]
  norm_num

/-- Negative planar witness: for the non-degenerate right triangle $A = (0, 0)$, $B = (2, 0)$,
$C = (0, 2)$ in $\mathbb{R}^2$, the cevians to $D = (1, 1)$, $E = (0, 1)$, and
$F = (1 / 2, 0)$ do not concur at any point. -/
theorem ceva_nonconcur_witness :
    let A : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let B : EuclideanSpace ℝ (Fin 2) := !₂[2, 0]
    let C : EuclideanSpace ℝ (Fin 2) := !₂[0, 2]
    let D : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    let E : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    let F : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 0]
    ¬ ∃ Q, Q ∈ segment ℝ A D ∧ Q ∈ segment ℝ B E ∧ Q ∈ segment ℝ C F := by
  intro A B C D E F
  have hdet : (triangleLiftMatrix A B C).det ≠ 0 := by
    simp only [triangleLiftMatrix, heightOneLift, Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one,
      Matrix.cons_val, A, B, C]
    norm_num
  have hABC : AffineIndependent ℝ ![A, B, C] :=
    affineIndependent_of_det_triangleLiftMatrix_ne_zero hdet
  have hD : D ∈ openSegment ℝ B C := ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
    ext i; fin_cases i <;> simp [B, C, D]⟩
  have hE : E ∈ openSegment ℝ A C := ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
    ext i; fin_cases i <;> simp [A, C, E]⟩
  have hF : F ∈ openSegment ℝ A B := ⟨3 / 4, 1 / 4, by norm_num, by norm_num, by norm_num, by
    ext i; fin_cases i <;> simp [A, B, F]; norm_num⟩
  rw [ceva_theorem_finTwo hABC hD hE hF]
  have hAE : dist A E = 1 := by rw [dist_finTwo_eq]; norm_num
  have hEC : dist E C = 1 := by rw [dist_finTwo_eq]; norm_num
  have hCD : dist C D = √2 := by rw [dist_finTwo_eq]; norm_num
  have hDB : dist D B = √2 := by rw [dist_finTwo_eq]; norm_num
  have hBF : dist B F = 3 / 2 := by
    rw [dist_finTwo_eq]
    norm_num
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
  have hFA : dist F A = 1 / 2 := by
    rw [dist_finTwo_eq]
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), one_div]
  rw [hAE, hEC, hCD, hDB, hBF, hFA]
  norm_num

end Papers.arxiv_2406_08378
