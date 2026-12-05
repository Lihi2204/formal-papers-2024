module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Slapar, "Polynomial convexity with
   degree bounds", arXiv:2403.14529, https://arxiv.org/abs/2403.14529. Original paper copyright
   (c) 2024 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.PolynomialHull.DegreeHull
public import PaperLib.Analysis.Complex.PolynomialHull.DegreeOne
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Ray

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Angle
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Ray

/-!
# Section 3 (Part 1): Finite Point Sets — Lemma 8 (`L1`), Collinearity, Uniqueness, and Remark 10

Formalization of the algebraic and chordal foundations of Section 3 of Marko Slapar, *"Polynomial
convexity with degree bounds"* (`arXiv:2403.14529v1`, lines 300–455):
* Cardinality $\le n$ interpolation (`isPolynomiallyConvexDeg₁_of_finite_ncard_le`).
* Lemma 8 (`\label{L1}`, `mem_polyHullDeg₁_range_iff_sameRay`): Lagrange/Vandermonde ray criterion
  for $n + 1$ distinct points in $\mathbb{C}$.
* Collinearity criterion (`isPolynomiallyConvexDeg₁_of_collinear`): any finite set of collinear
  points is $2$-polynomially convex (hence $d$-polynomially convex for all $d \ge 2$).
* Uniqueness of the extra point $w \in \mathcal{P}_n(K) \setminus K$ for any $n + 1$ distinct points
  when $n > 1$ (`subsingleton_polyHullDeg₁_sdiff_range`), proved unconditionally via cross-ratios.
* Remark 10 (`angle_signed_sum_mod_two_pi_of_mem_polyHullDeg₁`) for arbitrary chords $z_i z_k$.

Convex polygons (Proposition 9) are developed in
`Papers/arxiv_2403_14529/PointsPolygon.lean`, and triangles/orthocenters (Example 11) in
`Papers/arxiv_2403_14529/PointsTriangles.lean`.

## Source correspondence

In `main.tex` (Section 3, `arXiv:2403.14529v1`):
* Paragraph 1 (`main.tex:302–306`):
  `Papers.arxiv_2403_14529.isPolynomiallyConvexDeg₁_of_finite_ncard_le`.
* Lemma 8 (`\label{L1}`, `main.tex:309–314`):
  `Papers.arxiv_2403_14529.mem_polyHullDeg₁_range_iff_sameRay`,
  `Papers.arxiv_2403_14529.mem_polyHullDeg₁_range_iff_lagrange_pos`.
* Uniqueness in Proposition 9 (`main.tex:369, 438–441`):
  `Papers.arxiv_2403_14529.subsingleton_polyHullDeg₁_sdiff_range`.
* Remark 10 (`main.tex:446–455`):
  `Papers.arxiv_2403_14529.angle_signed_sum_mod_two_pi_of_mem_polyHullDeg₁`.
* Collinear case in Example 11 (`main.tex:460–461`):
  `Papers.arxiv_2403_14529.isPolynomiallyConvexDeg₁_of_collinear`,
  `Papers.arxiv_2403_14529.isPolynomiallyConvexDeg₁_two_of_collinear`.

## Formalization Notes

Remark 10 (`main.tex:446–455`) writes the chordal signed angle sum as a literal real equality
`... = π` rather than modulo $2\pi$; see `angle_signed_sum_mod_two_pi_of_mem_polyHullDeg₁` below
for the true congruence modulo $2\pi$, and `erratum_remark10_edge_angle_sum_ne_pi` /
`refute_remark10_literal` in `Papers/arxiv_2403_14529/PointsNonConvexErratum.lean` for the $n = 4$
refutation of the literal real equality. See also `Papers/arxiv_2403_14529/PointsPolygon.lean` and
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2403_14529

open Complex EuclideanGeometry InnerProductGeometry Polynomial Set
open scoped EuclideanGeometry Polynomial Real RealInnerProductSpace

/-! ### Section 3.1: Finite Interpolation and Lemma 8 -/

/-- Any finite subset $K \subseteq \mathbb{C}$ of cardinality at most $n$ is $n$-polynomially
convex (`main.tex:303–306`). -/
theorem isPolynomiallyConvexDeg₁_of_finite_ncard_le {n : ℕ} {K : Set ℂ}
    (hK : K.Finite) (hcard : K.ncard ≤ n) : IsPolynomiallyConvexDeg₁ (n : ℕ∞) K := by
  intro z hz
  have him : (toFinOne '' K).Finite := hK.image toFinOne
  have hncard : (toFinOne '' K).ncard ≤ n := (Set.ncard_image_le hK).trans hcard
  have hz' : toFinOne z ∈ polyHullDeg (n : ℕ∞) (toFinOne '' K) :=
    mem_polyHullDeg_toFinOne_iff.mpr hz
  have hmem := isPolynomiallyConvexDeg_of_finite_ncard_le him hncard hz'
  exact toFinOne_injective.mem_set_image.mp hmem

/-- The nodal product $D_i(z, w) = (z_i - w) \prod_{j \neq i} (z_i - z_j)$ appearing in Lemma 8
(`\label{L1}`, `main.tex:312`). -/
@[expose] def nodalProd {n : ℕ} (z : Fin (n + 1) → ℂ) (w : ℂ) (i : Fin (n + 1)) : ℂ :=
  (z i - w) * ∏ j ∈ Finset.univ.erase i, (z i - z j)

theorem nodalProd_def {n : ℕ} (z : Fin (n + 1) → ℂ) (w : ℂ) (i : Fin (n + 1)) :
    nodalProd z w i = (z i - w) * ∏ j ∈ Finset.univ.erase i, (z i - z j) :=
  rfl

@[simp, grind =]
theorem nodalProd_apply {n : ℕ} (z : Fin (n + 1) → ℂ) (w : ℂ) (i : Fin (n + 1)) :
    nodalProd z w i = (z i - w) * ∏ j ∈ Finset.univ.erase i, (z i - z j) :=
  rfl

/-- Evaluation of the $i$-th Lagrange basis polynomial of $z_0, \dots, z_n$ at $w$:
$L_i(w) = \frac{\prod_{j \neq i} (w - z_j)}{\prod_{j \neq i} (z_i - z_j)}$. -/
@[expose] noncomputable def lagrangeEval {n : ℕ} (z : Fin (n + 1) → ℂ) (w : ℂ)
    (i : Fin (n + 1)) : ℂ :=
  (Lagrange.basis Finset.univ z i).eval w

theorem lagrangeEval_def {n : ℕ} (z : Fin (n + 1) → ℂ) (w : ℂ) (i : Fin (n + 1)) :
    lagrangeEval z w i = (Lagrange.basis Finset.univ z i).eval w :=
  rfl

@[simp, grind =]
theorem lagrangeEval_apply {n : ℕ} (z : Fin (n + 1) → ℂ) (w : ℂ) (i : Fin (n + 1)) :
    lagrangeEval z w i = (Lagrange.basis Finset.univ z i).eval w :=
  rfl

theorem nodalProd_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : Function.Injective z)
    {w : ℂ} (hw : w ∉ Set.range z) (i : Fin (n + 1)) : nodalProd z w i ≠ 0 :=
  mul_ne_zero (sub_ne_zero.mpr fun h ↦ hw ⟨i, h⟩)
    (Finset.prod_ne_zero_iff.mpr fun _ hj ↦
      sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hj).1 (hz h).symm)

theorem lagrangeEval_mul_nodalProd {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : Function.Injective z)
    (w : ℂ) (i : Fin (n + 1)) :
    lagrangeEval z w i * nodalProd z w i = (-1) ^ n * ∏ j : Fin (n + 1), (z j - w) := by
  have hprod_ne : ∏ j ∈ Finset.univ.erase i, (z i - z j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ hj ↦
      sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hj).1 (hz h).symm
  rw [lagrangeEval, Lagrange.basis, Polynomial.eval_prod]
  have hcard : (Finset.univ.erase i).card = n := by simp
  have hlhs : ∏ j ∈ Finset.univ.erase i, (Lagrange.basisDivisor (z i) (z j)).eval w =
      (∏ j ∈ Finset.univ.erase i, (w - z j)) *
        (∏ j ∈ Finset.univ.erase i, (z i - z j))⁻¹ := by
    simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    ring
  rw [hlhs, nodalProd]
  have hcancel : (∏ j ∈ Finset.univ.erase i, (w - z j)) *
      (∏ j ∈ Finset.univ.erase i, (z i - z j))⁻¹ *
      ((z i - w) * ∏ j ∈ Finset.univ.erase i, (z i - z j)) =
      (z i - w) * ∏ j ∈ Finset.univ.erase i, (w - z j) := by
    field_simp [hprod_ne]
  rw [hcancel]
  have hsign : ∏ j ∈ Finset.univ.erase i, (w - z j) =
      (-1) ^ n * ∏ j ∈ Finset.univ.erase i, (z j - w) := by
    have : ∀ j ∈ Finset.univ.erase i, w - z j = (-1 : ℂ) * (z j - w) := fun _ _ ↦ by ring
    rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const, hcard]
  rw [hsign, mul_left_comm (z i - w), Finset.mul_prod_erase Finset.univ (fun j ↦ z j - w)
    (Finset.mem_univ i)]

theorem sum_lagrangeEval_eq_one {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : Function.Injective z)
    (w : ℂ) : ∑ i : Fin (n + 1), lagrangeEval z w i = 1 := by
  have hsum := Lagrange.sum_basis hz.injOn (Finset.univ_nonempty (α := Fin (n + 1)))
  have hev := congrArg (Polynomial.eval w) hsum
  simpa [lagrangeEval, Polynomial.eval_finsetSum] using hev

private lemma sum_norm_le_one_iff_forall_pos_of_sum_eq_one {ι : Type*} [Fintype ι] {a : ι → ℂ}
    (hsum : ∑ i, a i = 1) (hne : ∀ i, a i ≠ 0) :
    (∑ i, ‖a i‖ ≤ 1) ↔ ∀ i, (a i).im = 0 ∧ 0 < (a i).re := by
  constructor
  · intro hle i
    have hre_sum : ∑ j, (a j).re = 1 := by
      have := congrArg Complex.re hsum
      simpa using this
    have hre_le_norm : ∀ j, (a j).re ≤ ‖a j‖ := fun j ↦ Complex.re_le_norm (a j)
    have hsum_ge : 1 ≤ ∑ j, ‖a j‖ := by
      rw [← hre_sum]
      exact Finset.sum_le_sum fun j _ ↦ hre_le_norm j
    have hsum_eq : ∑ j, (‖a j‖ - (a j).re) = 0 := by
      rw [Finset.sum_sub_distrib]
      linarith
    have hterm_zero : ∀ j ∈ Finset.univ, ‖a j‖ - (a j).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr (hre_le_norm j)).mp hsum_eq
    have hi_eq : (a i).re = ‖a i‖ := by linarith [hterm_zero i (Finset.mem_univ i)]
    have him0 : (a i).im = 0 := by
      have hsq : (a i).re ^ 2 + (a i).im ^ 2 = ‖a i‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
      rw [hi_eq] at hsq
      nlinarith [sq_nonneg (a i).im]
    have hre_pos : 0 < (a i).re := by
      rw [hi_eq]
      exact norm_pos_iff.mpr (hne i)
    exact ⟨him0, hre_pos⟩
  · intro hpos
    have hnorm : ∀ i, ‖a i‖ = (a i).re := fun i ↦ by
      have hai : a i = ((a i).re : ℂ) := by apply Complex.ext <;> simp [(hpos i).1]
      conv_lhs => rw [hai]
      rw [Complex.norm_real, Real.norm_of_nonneg (hpos i).2.le]
    have hre_sum : ∑ i, (a i).re = 1 := by
      have := congrArg Complex.re hsum
      simpa using this
    simp_rw [hnorm]
    exact hre_sum.le

/-- Characterization of $w \in \mathcal{P}_n(\{z_0, \dots, z_n\})$ for
$w \notin \{z_0, \dots, z_n\}$ via positivity of all Lagrange basis evaluations
$L_i(w) \in (0, \infty)$. -/
theorem mem_polyHullDeg₁_range_iff_lagrange_pos {n : ℕ} {z : Fin (n + 1) → ℂ}
    (hz : Function.Injective z) {w : ℂ} (hw : w ∉ Set.range z) :
    w ∈ polyHullDeg₁ (n : ℕ∞) (Set.range z) ↔
      ∀ i : Fin (n + 1), (lagrangeEval z w i).im = 0 ∧ 0 < (lagrangeEval z w i).re := by
  have hl_ne : ∀ i : Fin (n + 1), lagrangeEval z w i ≠ 0 := fun i h0 ↦ by
    have hmul := lagrangeEval_mul_nodalProd hz w i
    rw [h0, zero_mul] at hmul
    have hne : (-1 : ℂ) ^ n * ∏ j : Fin (n + 1), (z j - w) ≠ 0 :=
      mul_ne_zero (pow_ne_zero n (by norm_num))
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr fun h ↦ hw ⟨j, h⟩)
    exact hne hmul.symm
  rw [← sum_norm_le_one_iff_forall_pos_of_sum_eq_one (sum_lagrangeEval_eq_one hz w) hl_ne]
  constructor
  · intro hw_hull
    let r : Fin (n + 1) → ℂ := fun i ↦ starRingEnd ℂ (lagrangeEval z w i) / ‖lagrangeEval z w i‖
    let P : ℂ[X] := Lagrange.interpolate Finset.univ z r
    have hP_deg : (P.natDegree : ℕ∞) ≤ (n : ℕ∞) := by
      refine Nat.cast_le.mpr ?_
      have hd := Lagrange.degree_interpolate_le (s := Finset.univ) r hz.injOn
      by_cases hP0 : P = 0
      · simp [hP0]
      · rw [Polynomial.degree_eq_natDegree hP0] at hd
        have hc : (Finset.univ : Finset (Fin (n + 1))).card - 1 = n := by simp
        exact WithBot.coe_le_coe.mp (hc ▸ hd)
    have hP_K : ∀ u ∈ Set.range z, ‖P.eval u‖ ≤ 1 := by
      rintro _ ⟨i, rfl⟩
      rw [Lagrange.eval_interpolate_at_node (s := Finset.univ) r hz.injOn (Finset.mem_univ i)]
      have hr_norm : ‖r i‖ = 1 := by
        rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr (hl_ne i))]
      exact hr_norm.le
    have hPw : P.eval w = ∑ i : Fin (n + 1), (‖lagrangeEval z w i‖ : ℂ) := by
      simp only [P, Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_C]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [r]
      have hmul : starRingEnd ℂ (lagrangeEval z w i) * lagrangeEval z w i =
          ((‖lagrangeEval z w i‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hne : (‖lagrangeEval z w i‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hl_ne i))
      calc starRingEnd ℂ (lagrangeEval z w i) / ↑‖lagrangeEval z w i‖ * lagrangeEval z w i
          = (starRingEnd ℂ (lagrangeEval z w i) * lagrangeEval z w i) /
              ↑‖lagrangeEval z w i‖ := div_mul_eq_mul_div _ _ _
        _ = (‖lagrangeEval z w i‖ : ℂ) ^ 2 / ↑‖lagrangeEval z w i‖ := by rw [hmul]; push_cast; rfl
        _ = (‖lagrangeEval z w i‖ : ℂ) := by rw [sq, mul_div_cancel_right₀ _ hne]
    have hle := hw_hull P hP_deg 1 hP_K
    rw [hPw, ← Complex.ofReal_sum, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at hle
    exact hle
  · intro hsum_le P hP c hc
    have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc (z 0) ⟨0, rfl⟩)
    let vals : Fin (n + 1) → ℂ := fun i ↦ P.eval (z i)
    have hP_eq : P = Lagrange.interpolate Finset.univ z vals := by
      refine Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hz.injOn ?_
        (Lagrange.degree_interpolate_lt vals hz.injOn) (fun i hi ↦ ?_)
      · have hP' : P.natDegree ≤ n := by exact_mod_cast hP
        have hlt_n : (P.natDegree : WithBot ℕ) < ((n + 1 : ℕ) : WithBot ℕ) :=
          WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hP')
        calc P.degree ≤ (P.natDegree : WithBot ℕ) := Polynomial.degree_le_natDegree
          _ < ((n + 1 : ℕ) : WithBot ℕ) := hlt_n
          _ = ((Finset.univ : Finset (Fin (n + 1))).card : WithBot ℕ) := by simp
      · exact (Lagrange.eval_interpolate_at_node vals hz.injOn hi).symm
    have hPw : P.eval w = ∑ i : Fin (n + 1), P.eval (z i) * lagrangeEval z w i := by
      conv_lhs => rw [hP_eq]
      simp [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, lagrangeEval, vals]
    rw [hPw]
    calc ‖∑ i : Fin (n + 1), P.eval (z i) * lagrangeEval z w i‖
        ≤ ∑ i : Fin (n + 1), ‖P.eval (z i) * lagrangeEval z w i‖ := norm_sum_le _ _
      _ = ∑ i : Fin (n + 1), ‖P.eval (z i)‖ * ‖lagrangeEval z w i‖ := by simp_rw [norm_mul]
      _ ≤ ∑ i : Fin (n + 1), c * ‖lagrangeEval z w i‖ :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hc (z i) ⟨i, rfl⟩) (norm_nonneg _)
      _ = c * ∑ i : Fin (n + 1), ‖lagrangeEval z w i‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left hsum_le hc0
      _ = c := mul_one c

/-- **Lemma 8** (`\label{L1}`, `main.tex:309–314`): let $K = \{z_0, \dots, z_n\}$ be a set of
$n + 1$ distinct points in $\mathbb{C}$ and let $w \notin K$. Then $w \in \mathcal{P}_n(K)$ if and
only if all the values $(z_i - w) \prod_{j \neq i} (z_i - z_j)$ ($i = 0, \dots, n$) lie on the same
real half-line from the origin (`∀ i j, SameRay ℝ (nodalProd z w i) (nodalProd z w j)`). -/
theorem mem_polyHullDeg₁_range_iff_sameRay {n : ℕ} {z : Fin (n + 1) → ℂ}
    (hz : Function.Injective z) {w : ℂ} (hw : w ∉ Set.range z) :
    w ∈ polyHullDeg₁ (n : ℕ∞) (Set.range z) ↔
      ∀ i j : Fin (n + 1), SameRay ℝ (nodalProd z w i) (nodalProd z w j) := by
  rw [mem_polyHullDeg₁_range_iff_lagrange_pos hz hw]
  set C_num : ℂ := (-1) ^ n * ∏ k : Fin (n + 1), (z k - w)
  have hnodal_ne : ∀ i, nodalProd z w i ≠ 0 := nodalProd_ne_zero hz hw
  constructor
  · intro hpos i j
    refine Or.inr (Or.inr ⟨(lagrangeEval z w i).re, (lagrangeEval z w j).re, (hpos i).2,
      (hpos j).2, ?_⟩)
    have hli : ((lagrangeEval z w i).re : ℂ) = lagrangeEval z w i :=
      Complex.ext rfl (hpos i).1.symm
    have hlj : ((lagrangeEval z w j).re : ℂ) = lagrangeEval z w j :=
      Complex.ext rfl (hpos j).1.symm
    rw [Complex.real_smul, Complex.real_smul, hli, hlj, lagrangeEval_mul_nodalProd hz w i,
      lagrangeEval_mul_nodalProd hz w j]
  · intro hray
    let D₀ : ℂ := nodalProd z w 0
    have hD₀_ne : D₀ ≠ 0 := hnodal_ne 0
    have hex_pos : ∀ j : Fin (n + 1), ∃ r > (0 : ℝ), nodalProd z w j = (r : ℂ) * D₀ := fun j ↦ by
      obtain ⟨r₁, r₂, hr₁, hr₂, heq⟩ := (hray j 0).exists_pos (hnodal_ne j) hD₀_ne
      refine ⟨r₂ / r₁, div_pos hr₂ hr₁, ?_⟩
      rw [Complex.real_smul, Complex.real_smul] at heq
      have hr₁_ne : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁.ne'
      push_cast
      calc nodalProd z w j = (r₁ : ℂ)⁻¹ * ((r₁ : ℂ) * nodalProd z w j) := by
              rw [← mul_assoc, inv_mul_cancel₀ hr₁_ne, one_mul]
        _ = (r₁ : ℂ)⁻¹ * ((r₂ : ℂ) * D₀) := by rw [heq]
        _ = (r₂ : ℂ) / (r₁ : ℂ) * D₀ := by ring
    choose r hr_pos hr_eq using hex_pos
    have hl_eq : ∀ j : Fin (n + 1), lagrangeEval z w j = ((r j)⁻¹ : ℝ) * (C_num / D₀) := fun j ↦ by
      have hmul := lagrangeEval_mul_nodalProd hz w j
      change lagrangeEval z w j * nodalProd z w j = C_num at hmul
      rw [hr_eq j] at hmul
      have hrj_ne : ((r j : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr_pos j).ne'
      push_cast
      calc lagrangeEval z w j
          = (lagrangeEval z w j * ((r j : ℂ) * D₀)) / ((r j : ℂ) * D₀) := by
              rw [mul_div_cancel_right₀ _ (mul_ne_zero hrj_ne hD₀_ne)]
        _ = C_num / ((r j : ℂ) * D₀) := by rw [hmul]
        _ = (r j : ℂ)⁻¹ * (C_num / D₀) := by field_simp [hrj_ne, hD₀_ne]
    have hsum1 := sum_lagrangeEval_eq_one hz w
    simp_rw [hl_eq] at hsum1
    rw [← Finset.sum_mul] at hsum1
    set S : ℝ := ∑ j : Fin (n + 1), (r j)⁻¹
    have hS_pos : 0 < S := Finset.sum_pos (fun j _ ↦ inv_pos.mpr (hr_pos j)) Finset.univ_nonempty
    have hCD₀ : C_num / D₀ = ((S⁻¹ : ℝ) : ℂ) := by
      have hS_cast : ∑ x : Fin (n + 1), (((r x)⁻¹ : ℝ) : ℂ) = (S : ℂ) := by simp [S]
      rw [hS_cast] at hsum1
      push_cast
      exact eq_inv_of_mul_eq_one_right hsum1
    intro i
    rw [hl_eq i, hCD₀, ← Complex.ofReal_mul]
    simp only [Complex.ofReal_im, Complex.ofReal_re, true_and]
    exact mul_pos (inv_pos.mpr (hr_pos i)) (inv_pos.mpr hS_pos)

/-! ### Section 3.2: Collinear Sets and Uniqueness of the Extra Hull Point (`n > 1`) -/

/-- Any compact subset $K \subseteq \mathbb{C}$ consisting of collinear points is
$2$-polynomially convex (`main.tex:460–461`). -/
theorem isPolynomiallyConvexDeg₁_two_of_collinear {K : Set ℂ} (hK : IsCompact K)
    (hcol : Collinear ℝ K) : IsPolynomiallyConvexDeg₁ 2 K := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · intro z hz
    have h0 : toFinOne z ∈ polyHullDeg 2 (∅ : Set (Fin 1 → ℂ)) := by
      simpa using mem_polyHullDeg_toFinOne_iff.mpr hz
    simp at h0
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem hp₀).mp hcol
  by_cases hv0 : v = 0
  · have hsub : K = {p₀} := Subset.antisymm
      (fun p hp ↦ by obtain ⟨r, rfl⟩ := hv p hp; simp [hv0])
      (singleton_subset_iff.mpr hp₀)
    rw [hsub]
    exact isPolynomiallyConvexDeg₁_of_finite_ncard_le (finite_singleton p₀) (by simp)
  let φ : ℂ → ℂ := fun z ↦ v * z + p₀
  let ψ : ℂ → ℂ := fun w ↦ v⁻¹ * (w - p₀)
  let K₀ : Set ℂ := ψ '' K
  have hφψ : ∀ w : ℂ, φ (ψ w) = w := fun w ↦ by
    dsimp [φ, ψ]
    rw [← mul_assoc, mul_inv_cancel₀ hv0, one_mul, sub_add_cancel]
  have hK₀_compact : IsCompact K₀ := hK.image (by fun_prop)
  have hK_eq : K = φ '' K₀ := by
    ext w
    simp only [K₀, mem_image]
    constructor
    · intro hw
      exact ⟨ψ w, ⟨w, hw, rfl⟩, hφψ w⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      rwa [hφψ u]
  have hK₀_real : ∀ x ∈ K₀, x.im = 0 := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨r, rfl⟩ := hv p hp
    have : ψ (r • v +ᵥ p₀) = (r : ℂ) := by
      change v⁻¹ * ((r • v + p₀) - p₀) = (r : ℂ)
      rw [add_sub_cancel_right, Complex.real_smul, mul_left_comm, inv_mul_cancel₀ hv0, mul_one]
    rw [this, Complex.ofReal_im]
  suffices hK₀_conv : IsPolynomiallyConvexDeg₁ 2 K₀ by
    intro w hw
    have hw_eq : w = φ (ψ w) := (hφψ w).symm
    rw [hw_eq, hK_eq] at hw ⊢
    have hψw : ψ w ∈ polyHullDeg₁ 2 K₀ := (mem_polyHullDeg₁_image_affine hv0).mp hw
    exact mem_image_of_mem φ (hK₀_conv hψw)
  intro z₀ hz₀
  by_contra hz₀_not
  set f : ℂ → ℝ := fun x ↦ (x.re - z₀.re) ^ 2
  obtain ⟨M, hM⟩ := hK₀_compact.bddAbove_image (by fun_prop : Continuous f).continuousOn
  set ε : ℝ := (|M| + 1)⁻¹
  have hε_pos : 0 < ε := by positivity
  have hεf : ∀ x ∈ K₀, ε * f x < 1 := fun x hx ↦ by
    have hle : f x ≤ |M| := (hM (mem_image_of_mem f hx)).trans (le_abs_self M)
    calc ε * f x ≤ ε * |M| := mul_le_mul_of_nonneg_left hle hε_pos.le
      _ < ε * (|M| + 1) := by gcongr; linarith
      _ = 1 := inv_mul_cancel₀ (by positivity)
  let P : ℂ[X] := 1 - C (ε : ℂ) * (Polynomial.X - C (z₀.re : ℂ)) ^ 2
  have hP_deg : (P.natDegree : ℕ∞) ≤ 2 := by
    refine Nat.cast_le.mpr ((Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_))
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_pow]
    have h1 : (Polynomial.X - C (z₀.re : ℂ)).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    exact Nat.mul_le_mul_left 2 h1
  have hPz₀ : P.eval z₀ = ((1 + ε * z₀.im ^ 2 : ℝ) : ℂ) := by
    simp only [P, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    have hz_sub : z₀ - (z₀.re : ℂ) = (z₀.im : ℂ) * I := by
      apply Complex.ext <;> simp
    rw [hz_sub, mul_pow, Complex.I_sq]
    push_cast; ring
  have hPK₀ : ∀ x ∈ K₀, P.eval x = ((1 - ε * f x : ℝ) : ℂ) := fun x hx ↦ by
    have hx_eq : x = (x.re : ℂ) := by
      apply Complex.ext
      · simp
      · simp [hK₀_real x hx]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    conv_lhs => rw [hx_eq]
    push_cast [f]; ring
  have hcontP : Continuous (fun x : ℂ ↦ ‖P.eval x‖) := P.differentiable.continuous.norm
  obtain ⟨x₀, hx₀, hmax⟩ := hK₀_compact.exists_isMaxOn ⟨ψ p₀, mem_image_of_mem ψ hp₀⟩
    hcontP.continuousOn
  have hle := hz₀ P hP_deg ‖P.eval x₀‖ fun x hx ↦ isMaxOn_iff.mp hmax x hx
  rw [hPz₀, hPK₀ x₀ hx₀, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by linarith [hεf x₀ hx₀])] at hle
  have hfx₀_nn : 0 ≤ f x₀ := sq_nonneg (x₀.re - z₀.re)
  have hfx₀ : (x₀.re - z₀.re) ^ 2 = 0 := by nlinarith [sq_nonneg z₀.im]
  have him₀_sq : z₀.im ^ 2 = 0 := by nlinarith [hfx₀_nn]
  have hx₀_eq_z₀ : x₀ = z₀ := by
    apply Complex.ext
    · linarith [sq_eq_zero_iff.mp hfx₀]
    · rw [hK₀_real x₀ hx₀, sq_eq_zero_iff.mp him₀_sq]
  exact hz₀_not (hx₀_eq_z₀ ▸ hx₀)

/-- Any finite set of collinear points in $\mathbb{C}$ is $d$-polynomially convex for every
$d \ge 2$ (`main.tex:460–461`). -/
theorem isPolynomiallyConvexDeg₁_of_collinear {d : ℕ} (hd : 2 ≤ d) {K : Set ℂ}
    (hK : K.Finite) (hcol : Collinear ℝ K) : IsPolynomiallyConvexDeg₁ (d : ℕ∞) K :=
  (polyHullDeg₁_anti (Nat.cast_le.mpr hd) K).trans
    (isPolynomiallyConvexDeg₁_two_of_collinear hK.isCompact hcol)

/-- **Uniqueness of the extra point in $\mathcal{P}_n(K) \setminus K$** (`main.tex:369`, `498`):
for $n > 1$ and any $n + 1$ distinct points $z_0, \dots, z_n \in \mathbb{C}$, the set
$\mathcal{P}_n(\{z_0, \dots, z_n\}) \setminus \{z_0, \dots, z_n\}$ contains at most one point. -/
theorem subsingleton_polyHullDeg₁_sdiff_range {n : ℕ} (hn : 1 < n) {z : Fin (n + 1) → ℂ}
    (hz : Function.Injective z) :
    (polyHullDeg₁ (n : ℕ∞) (Set.range z) \ Set.range z).Subsingleton := by
  rintro w₁ ⟨hw₁_hull, hw₁_not⟩ w₂ ⟨hw₂_hull, hw₂_not⟩
  by_contra hw_ne
  have hray₁ := (mem_polyHullDeg₁_range_iff_sameRay hz hw₁_not).mp hw₁_hull
  have hray₂ := (mem_polyHullDeg₁_range_iff_sameRay hz hw₂_not).mp hw₂_hull
  let u : ℂ := (z 0 - w₁) / (z 0 - w₂)
  have hzw₂_ne : ∀ i, z i - w₂ ≠ 0 := fun i h ↦ hw₂_not ⟨i, sub_eq_zero.mp h⟩
  have hzw₁_ne : ∀ i, z i - w₁ ≠ 0 := fun i h ↦ hw₁_not ⟨i, sub_eq_zero.mp h⟩
  have hratio_pos : ∀ i : Fin (n + 1), ∃ t > (0 : ℝ), (z i - w₁) / (z i - w₂) = (t : ℂ) * u := by
    intro i
    have hprod_ne : ∏ j ∈ Finset.univ.erase i, (z i - z j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦
        sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hj).1 (hz h).symm
    obtain ⟨a₁, b₁, ha₁, hb₁, heq₁⟩ := (hray₁ i 0).exists_pos
      (nodalProd_ne_zero hz hw₁_not i) (nodalProd_ne_zero hz hw₁_not 0)
    obtain ⟨a₂, b₂, ha₂, hb₂, heq₂⟩ := (hray₂ i 0).exists_pos
      (nodalProd_ne_zero hz hw₂_not i) (nodalProd_ne_zero hz hw₂_not 0)
    rw [Complex.real_smul, Complex.real_smul] at heq₁ heq₂
    have hquot : nodalProd z w₁ i / nodalProd z w₂ i = (z i - w₁) / (z i - w₂) :=
      mul_div_mul_right (z i - w₁) (z i - w₂) hprod_ne
    have hquot0 : nodalProd z w₁ 0 / nodalProd z w₂ 0 = u := by
      have hp0 : ∏ j ∈ Finset.univ.erase (0 : Fin (n + 1)), (z 0 - z j) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j hj ↦
          sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hj).1 (hz h).symm
      exact mul_div_mul_right (z 0 - w₁) (z 0 - w₂) hp0
    refine ⟨(b₁ * a₂) / (a₁ * b₂), by positivity, ?_⟩
    rw [← hquot, ← hquot0]
    have ha₁C : (a₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha₁.ne'
    have hb₂C : (b₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb₂.ne'
    have ha₂C : (a₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha₂.ne'
    have hN₁ : nodalProd z w₁ i = (b₁ : ℂ) / (a₁ : ℂ) * nodalProd z w₁ 0 := by
      calc nodalProd z w₁ i = (a₁ : ℂ)⁻¹ * ((a₁ : ℂ) * nodalProd z w₁ i) := by
              rw [← mul_assoc, inv_mul_cancel₀ ha₁C, one_mul]
        _ = (a₁ : ℂ)⁻¹ * ((b₁ : ℂ) * nodalProd z w₁ 0) := by rw [heq₁]
        _ = (b₁ : ℂ) / (a₁ : ℂ) * nodalProd z w₁ 0 := by ring
    have hN₂ : nodalProd z w₂ i = (b₂ : ℂ) / (a₂ : ℂ) * nodalProd z w₂ 0 := by
      calc nodalProd z w₂ i = (a₂ : ℂ)⁻¹ * ((a₂ : ℂ) * nodalProd z w₂ i) := by
              rw [← mul_assoc, inv_mul_cancel₀ ha₂C, one_mul]
        _ = (a₂ : ℂ)⁻¹ * ((b₂ : ℂ) * nodalProd z w₂ 0) := by rw [heq₂]
        _ = (b₂ : ℂ) / (a₂ : ℂ) * nodalProd z w₂ 0 := by ring
    rw [hN₁, hN₂]
    push_cast
    field_simp [ha₁C, hb₂C, ha₂C, nodalProd_ne_zero hz hw₂_not 0]
  choose t ht_pos ht_eq using hratio_pos
  by_cases hu_im : u.im = 0
  · have hcol : Collinear ℝ (Set.range z) := by
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨w₂, w₁ - w₂, ?_⟩
      rintro _ ⟨i, rfl⟩
      let s_i : ℝ := t i * u.re
      have hsi_eq : ((z i - w₁) / (z i - w₂)) = (s_i : ℂ) := by
        rw [ht_eq i]
        have hu_re : u = (u.re : ℂ) := by
          apply Complex.ext
          · simp
          · simp [hu_im]
        rw [hu_re]
        push_cast [s_i]; rfl
      have hsi_ne_one : s_i ≠ 1 := by
        intro hs1
        have h1 : (z i - w₁) / (z i - w₂) = 1 := by rw [hsi_eq, hs1, Complex.ofReal_one]
        have h2 : z i - w₁ = z i - w₂ := (div_eq_one_iff_eq (hzw₂_ne i)).mp h1
        exact hw_ne (by linear_combination -h2)
      refine ⟨(1 - s_i)⁻¹, ?_⟩
      have hlin : z i - w₁ = (s_i : ℂ) * (z i - w₂) := (div_eq_iff (hzw₂_ne i)).mp hsi_eq
      have hsub_ne : (1 : ℂ) - (s_i : ℂ) ≠ 0 := by
        intro h0
        apply hsi_ne_one
        have : ((1 - s_i : ℝ) : ℂ) = 0 := by push_cast; exact h0
        linarith [Complex.ofReal_eq_zero.mp this]
      have hzi : z i = ((1 : ℂ) - (s_i : ℂ))⁻¹ * (w₁ - w₂) + w₂ := by
        apply mul_left_cancel₀ hsub_ne
        calc ((1 : ℂ) - (s_i : ℂ)) * z i
            = (z i - w₁) - (s_i : ℂ) * (z i - w₂) + (w₁ - w₂) +
                ((1 : ℂ) - (s_i : ℂ)) * w₂ := by ring
          _ = 0 + (w₁ - w₂) + ((1 : ℂ) - (s_i : ℂ)) * w₂ := by rw [hlin, sub_self]
          _ = ((1 : ℂ) - (s_i : ℂ)) * (((1 : ℂ) - (s_i : ℂ))⁻¹ * (w₁ - w₂) + w₂) := by
              rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hsub_ne, one_mul]; ring
      change z i = (1 - s_i)⁻¹ • (w₁ - w₂) + w₂
      rw [Complex.real_smul]
      convert hzi using 2
      push_cast; rfl
    have hconv := isPolynomiallyConvexDeg₁_of_collinear (by omega : 2 ≤ n) (Set.finite_range z) hcol
    exact hw₁_not (hconv hw₁_hull)
  · have hw₁_conv : w₁ ∈ convexHull ℝ (Set.range z) := by
      rw [← polyHullDeg₁_one_eq_convexHull (Set.finite_range z).isCompact]
      exact polyHullDeg₁_anti (Nat.cast_le.mpr (by omega : 1 ≤ n)) (Set.range z) hw₁_hull
    have hdiff_ne : w₁ - w₂ ≠ 0 := sub_ne_zero.mpr hw_ne
    let φ : ℂ →ᵃ[ℝ] ℝ :=
      { toFun := fun ζ ↦ ((ζ - w₁) / (w₁ - w₂)).im
        linear :=
          { toFun := fun ζ ↦ (ζ / (w₁ - w₂)).im
            map_add' := fun x y ↦ by rw [add_div, Complex.add_im]
            map_smul' := fun r x ↦ by simp [Complex.real_smul, mul_div_assoc] }
        map_vadd' := fun v x ↦ by
          simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk]
          rw [add_sub_assoc, add_div, Complex.add_im] }
    have hφ_w₁ : φ w₁ = 0 := by simp [φ]
    have hφ_sign : ∀ i : Fin (n + 1), 0 < u.im * φ (z i) := fun i ↦ by
      have h1 : (z i - w₁) / (z i - w₂) = (t i : ℂ) * u := ht_eq i
      have h1_ne : (1 : ℂ) - (t i : ℂ) * u ≠ 0 := by
        intro h0
        have heq1 : (t i : ℂ) * u = 1 := (sub_eq_zero.mp h0).symm
        rw [← h1] at heq1
        have := (div_eq_one_iff_eq (hzw₂_ne i)).mp heq1
        exact hw_ne (by linear_combination -this)
      have hquot_eq : (z i - w₁) / (w₁ - w₂) = ((t i : ℂ) * u) / (1 - (t i : ℂ) * u) := by
        have hlin : z i - w₁ = ((t i : ℂ) * u) * (z i - w₂) := (div_eq_iff (hzw₂_ne i)).mp h1
        have hrel : (z i - w₁) * (1 - (t i : ℂ) * u) = ((t i : ℂ) * u) * (w₁ - w₂) := by
          linear_combination hlin
        exact (div_eq_div_iff hdiff_ne h1_ne).mpr hrel
      have him_calc : (((t i : ℂ) * u) / (1 - (t i : ℂ) * u)).im =
          t i * u.im / Complex.normSq (1 - (t i : ℂ) * u) := by
        rw [Complex.div_im, ← sub_div]
        congr 1
        simp only [Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im,
          Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      change 0 < u.im * ((z i - w₁) / (w₁ - w₂)).im
      rw [hquot_eq, him_calc]
      have hnsq_pos : 0 < Complex.normSq (1 - (t i : ℂ) * u) := Complex.normSq_pos.mpr h1_ne
      have hu_sq : 0 < u.im * (t i * u.im) := by
        have : u.im * (t i * u.im) = t i * u.im ^ 2 := by ring
        rw [this]
        exact mul_pos (ht_pos i) (sq_pos_of_ne_zero hu_im)
      rw [mul_div_assoc']
      exact div_pos hu_sq hnsq_pos
    rcases lt_or_gt_of_ne hu_im with hu_neg | hu_pos
    · have hS_conv : Convex ℝ {ζ : ℂ | φ ζ < 0} := (convex_Iio (0 : ℝ)).affine_preimage φ
      have hsub : Set.range z ⊆ {ζ : ℂ | φ ζ < 0} := by
        rintro _ ⟨i, rfl⟩
        exact neg_of_mul_pos_right (hφ_sign i) hu_neg.le
      have hw₁_lt : φ w₁ < 0 := convexHull_min hsub hS_conv hw₁_conv
      linarith
    · have hS_conv : Convex ℝ {ζ : ℂ | 0 < φ ζ} := (convex_Ioi (0 : ℝ)).affine_preimage φ
      have hsub : Set.range z ⊆ {ζ : ℂ | 0 < φ ζ} := by
        rintro _ ⟨i, rfl⟩
        exact pos_of_mul_pos_right (hφ_sign i) hu_pos.le
      have hw₁_gt : 0 < φ w₁ := convexHull_min hsub hS_conv hw₁_conv
      linarith

/-! ### Section 3.3: Chordal Angle-Sum Formula (Remark 10) -/

/-- Two nonzero complex numbers lie on the same open ray iff their quotient is a positive real
number. -/
theorem sameRay_iff_div_pos_real {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    SameRay ℝ a b ↔ (a / b).im = 0 ∧ 0 < (a / b).re := by
  constructor
  · intro h
    obtain ⟨r₁, r₂, hr₁, hr₂, heq⟩ := h.exists_pos ha hb
    rw [Complex.real_smul, Complex.real_smul] at heq
    have hab : a / b = ((r₂ / r₁ : ℝ) : ℂ) := by
      have hr₁C : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁.ne'
      rw [div_eq_iff hb]
      push_cast
      calc a = (r₁ : ℂ)⁻¹ * ((r₁ : ℂ) * a) := by rw [← mul_assoc, inv_mul_cancel₀ hr₁C, one_mul]
        _ = (r₁ : ℂ)⁻¹ * ((r₂ : ℂ) * b) := by rw [heq]
        _ = (r₂ : ℂ) / (r₁ : ℂ) * b := by ring
    rw [hab, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, div_pos hr₂ hr₁⟩
  · rintro ⟨him, hre⟩
    have hab : a = ((a / b).re : ℝ) • b := by
      have hdiv : a / b = ((a / b).re : ℂ) := by apply Complex.ext <;> simp [him]
      rw [Complex.real_smul, ← hdiv, div_mul_cancel₀ _ hb]
    rw [hab]
    exact SameRay.sameRay_pos_smul_left b hre

/-- Ratio of nodal products at two distinct vertices $k \neq i$:
$D_k(z, w) / D_i(z, w) = -\frac{z_k - w}{z_i - w} \prod_{j \neq i, k} \frac{z_k - z_j}{z_i - z_j}$.
-/
theorem ratio_nodalProd_eq {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : Function.Injective z)
    {w : ℂ} (hw : w ∉ Set.range z) (i k : Fin (n + 1)) (hik : i ≠ k) :
    nodalProd z w k / nodalProd z w i =
      -((z k - w) / (z i - w)) *
        ∏ j ∈ (Finset.univ.erase i).erase k, ((z k - z j) / (z i - z j)) := by
  have hzw_ne : z i - w ≠ 0 := sub_ne_zero.mpr fun h ↦ hw ⟨i, h⟩
  have hzij_ne : ∀ j ∈ Finset.univ.erase i, z i - z j ≠ 0 := fun j hj ↦
    sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hj).1 (hz h).symm
  have hki_mem_i : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩
  have hik_mem_k : i ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩
  have hset_eq : (Finset.univ.erase k).erase i = (Finset.univ.erase i).erase k := by
    ext j; simp [and_comm]
  have hprod_i : ∏ j ∈ Finset.univ.erase i, (z i - z j) =
      (z i - z k) * ∏ j ∈ (Finset.univ.erase i).erase k, (z i - z j) :=
    (Finset.mul_prod_erase _ _ hki_mem_i).symm
  have hprod_k : ∏ j ∈ Finset.univ.erase k, (z k - z j) =
      (z k - z i) * ∏ j ∈ (Finset.univ.erase i).erase k, (z k - z j) := by
    rw [← hset_eq]
    exact (Finset.mul_prod_erase _ _ hik_mem_k).symm
  have hzik_ne : z i - z k ≠ 0 := hzij_ne k hki_mem_i
  have hrest_ne : ∏ j ∈ (Finset.univ.erase i).erase k, (z i - z j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ hzij_ne j (Finset.mem_of_mem_erase hj)
  rw [nodalProd, nodalProd, hprod_k, hprod_i, Finset.prod_div_distrib]
  have hsign : (z k - z i) / (z i - z k) = -1 := by
    rw [div_eq_iff hzik_ne]; ring
  calc ((z k - w) * ((z k - z i) * ∏ j ∈ (Finset.univ.erase i).erase k, (z k - z j))) /
        ((z i - w) * ((z i - z k) * ∏ j ∈ (Finset.univ.erase i).erase k, (z i - z j)))
      = ((z k - w) / (z i - w)) * ((z k - z i) / (z i - z k)) *
          ((∏ j ∈ (Finset.univ.erase i).erase k, (z k - z j)) /
            (∏ j ∈ (Finset.univ.erase i).erase k, (z i - z j))) := by
        field_simp [hzw_ne, hzik_ne, hrest_ne]
    _ = -((z k - w) / (z i - w)) *
          ((∏ j ∈ (Finset.univ.erase i).erase k, (z k - z j)) /
            (∏ j ∈ (Finset.univ.erase i).erase k, (z i - z j))) := by
        rw [hsign]; ring

/-- When $(p_3 - p_2) / (p_1 - p_2)$ has positive imaginary part, the unoriented angle
$\angle p_1 p_2 p_3$ equals $\arg((p_3 - p_2) / (p_1 - p_2))$. -/
theorem angle_eq_arg_of_im_pos {p₁ p₂ p₃ : ℂ} (h : 0 < ((p₃ - p₂) / (p₁ - p₂)).im) :
    ∠ p₁ p₂ p₃ = ((p₃ - p₂) / (p₁ - p₂)).arg := by
  have hp₃₂ : p₃ - p₂ ≠ 0 := by intro h0; simp [h0] at h
  have hp₁₂ : p₁ - p₂ ≠ 0 := by intro h0; simp [h0] at h
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, InnerProductGeometry.angle_comm,
    Complex.angle_eq_abs_arg hp₃₂ hp₁₂]
  exact abs_of_nonneg (Complex.arg_nonneg_iff.mpr h.le)

/-- When $(p_3 - p_2) / (p_1 - p_2)$ has negative imaginary part, the unoriented angle
$\angle p_1 p_2 p_3$ equals $-\arg((p_3 - p_2) / (p_1 - p_2))$. -/
theorem angle_eq_neg_arg_of_im_neg {p₁ p₂ p₃ : ℂ} (h : ((p₃ - p₂) / (p₁ - p₂)).im < 0) :
    ∠ p₁ p₂ p₃ = -((p₃ - p₂) / (p₁ - p₂)).arg := by
  have hp₃₂ : p₃ - p₂ ≠ 0 := by intro h0; simp [h0] at h
  have hp₁₂ : p₁ - p₂ ≠ 0 := by intro h0; simp [h0] at h
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, InnerProductGeometry.angle_comm,
    Complex.angle_eq_abs_arg hp₃₂ hp₁₂]
  exact abs_of_neg (Complex.arg_neg_iff.mpr h)

/-- Equivalence between positive imaginary part of $(b - p)/(a - p)$ and $(p - a)/(b - a)$ for
$a \neq b$. -/
theorem im_div_sub_pos_iff {a b p : ℂ} (hab : a ≠ b) :
    0 < ((b - p) / (a - p)).im ↔ 0 < ((p - a) / (b - a)).im := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  by_cases hap : a - p = 0
  · have hp_eq : p = a := (sub_eq_zero.mp hap).symm
    simp [hp_eq]
  have hp_eq_a : p - a ≠ 0 := fun h0 ↦ hap (by linear_combination -h0)
  have hrel : (b - p) / (a - p) = 1 - ((p - a) / (b - a))⁻¹ := by
    rw [inv_div]
    field_simp [hap, hp_eq_a]
    ring
  rw [hrel, Complex.sub_im, Complex.one_im, zero_sub, Complex.inv_im, neg_div, neg_neg]
  have hnsq_pos : 0 < Complex.normSq ((p - a) / (b - a)) :=
    Complex.normSq_pos.mpr (div_ne_zero hp_eq_a hba)
  exact div_pos_iff_of_pos_right hnsq_pos

/-- A nonzero complex number lies in $(0, \infty)$ iff its argument in $\mathbb{R} / 2\pi\mathbb{Z}$
is zero. -/
theorem pos_real_iff_arg_coe_angle_eq_zero {u : ℂ} (hu : u ≠ 0) :
    (u.im = 0 ∧ 0 < u.re) ↔ (u.arg : Real.Angle) = 0 := by
  constructor
  · rintro ⟨him, hre⟩
    have harg : u.arg = 0 := Complex.arg_eq_zero_iff.mpr ⟨hre.le, him⟩
    simp [harg]
  · intro hcoe
    have harg0 : u.arg = 0 := by
      have h1 : (u.arg : Real.Angle).toReal = (0 : Real.Angle).toReal := congrArg _ hcoe
      rwa [Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr (Complex.arg_mem_Ioc u),
        Real.Angle.toReal_zero] at h1
    obtain ⟨hre_nn, him0⟩ := Complex.arg_eq_zero_iff.mp harg0
    refine ⟨him0, lt_of_le_of_ne hre_nn fun hre0 ↦ hu ?_⟩
    apply Complex.ext
    · exact hre0.symm
    · exact him0

/-- Additivity of `Complex.arg` in `Real.Angle` over a finite product of nonzero complex numbers. -/
theorem prod_arg_coe_angle {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ j ∈ s, f j ≠ 0) :
    ((∏ j ∈ s, f j).arg : Real.Angle) = ∑ j ∈ s, ((f j).arg : Real.Angle) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ j ∈ s, f j ≠ 0 := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hprod_ne : ∏ j ∈ s, f j ≠ 0 := Finset.prod_ne_zero_iff.mpr hfs
    rw [Finset.prod_insert ha, Complex.arg_mul_coe_angle hfa hprod_ne, ih hfs,
      Finset.sum_insert ha]

/-- **Remark 10** (`main.tex:446–455`): for $n + 1$ distinct points
$z_0, \dots, z_n \in \mathbb{C}$, a point $w \in \mathcal{P}_n(K) \setminus K$, and any chord
$z_i z_k$ ($i \neq k$) such that $w$ and all other vertices $z_j$ ($j \neq i, k$) do not lie on
the line through $z_i$ and $z_k$, the signed angle combination
$\beta + \sum_{j \neq i, k} \epsilon_j \alpha_j$ equals $\pi$ modulo $2\pi$, where $\epsilon_j = +1$
if $z_j$ lies in the same open half-plane of $z_i z_k$ as $w$ and $\epsilon_j = -1$ if $z_j$ lies
in the opposite open half-plane. -/
theorem angle_signed_sum_mod_two_pi_of_mem_polyHullDeg₁ {n : ℕ} {z : Fin (n + 1) → ℂ}
    (hz : Function.Injective z) {w : ℂ} (hw_hull : w ∈ polyHullDeg₁ (n : ℕ∞) (Set.range z))
    (hw_not : w ∉ Set.range z) {i k : Fin (n + 1)} (hik : i ≠ k)
    (hw_side : ((w - z i) / (z k - z i)).im ≠ 0)
    (hz_side : ∀ j ∈ (Finset.univ.erase i).erase k, ((z j - z i) / (z k - z i)).im ≠ 0) :
    ((∠ (z i) w (z k) +
      ∑ j ∈ (Finset.univ.erase i).erase k,
        (if 0 < ((w - z i) / (z k - z i)).im * ((z j - z i) / (z k - z i)).im
          then (1 : ℝ) else -1) * ∠ (z i) (z j) (z k) : ℝ) : Real.Angle) = (π : Real.Angle) := by
  have hray := (mem_polyHullDeg₁_range_iff_sameRay hz hw_not).mp hw_hull k i
  have hpos := (sameRay_iff_div_pos_real (nodalProd_ne_zero hz hw_not k)
    (nodalProd_ne_zero hz hw_not i)).mp hray
  have hquot := ratio_nodalProd_eq hz hw_not i k hik
  rw [hquot] at hpos
  have hzw_k : z k - w ≠ 0 := sub_ne_zero.mpr fun h ↦ hw_not ⟨k, h⟩
  have hzw_i : z i - w ≠ 0 := sub_ne_zero.mpr fun h ↦ hw_not ⟨i, h⟩
  have hdiv_w_ne : (z k - w) / (z i - w) ≠ 0 := div_ne_zero hzw_k hzw_i
  have hdiv_j_ne : ∀ j ∈ (Finset.univ.erase i).erase k, (z k - z j) / (z i - z j) ≠ 0 := by
    intro j hj
    have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
    have hji : j ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj)).1
    exact div_ne_zero (sub_ne_zero.mpr fun h ↦ hjk (hz h.symm))
      (sub_ne_zero.mpr fun h ↦ hji (hz h.symm))
  have hprod_ne : ∏ j ∈ (Finset.univ.erase i).erase k, ((z k - z j) / (z i - z j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hdiv_j_ne
  have htot_ne : -((z k - w) / (z i - w)) *
      ∏ j ∈ (Finset.univ.erase i).erase k, ((z k - z j) / (z i - z j)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr hdiv_w_ne) hprod_ne
  have harg0 : ((-((z k - w) / (z i - w)) *
      ∏ j ∈ (Finset.univ.erase i).erase k, ((z k - z j) / (z i - z j))).arg : Real.Angle) = 0 :=
    (pos_real_iff_arg_coe_angle_eq_zero htot_ne).mp hpos
  rw [Complex.arg_mul_coe_angle (neg_ne_zero.mpr hdiv_w_ne) hprod_ne,
    Complex.arg_neg_coe_angle hdiv_w_ne,
    prod_arg_coe_angle _ _ hdiv_j_ne] at harg0
  have hsign_iff : ∀ p : ℂ, ((p - z i) / (z k - z i)).im ≠ 0 →
      (0 < ((z k - p) / (z i - p)).im ↔ 0 < ((p - z i) / (z k - z i)).im) ∧
      (((z k - p) / (z i - p)).im < 0 ↔ ((p - z i) / (z k - z i)).im < 0) := fun p hp ↦ by
    have hp_iff := im_div_sub_pos_iff (p := p) (hz.ne hik)
    refine ⟨hp_iff, ?_⟩
    constructor
    · intro hlt
      rcases lt_or_gt_of_ne hp with hneg | hpos'
      · exact hneg
      · linarith [hp_iff.mpr hpos']
    · intro hlt
      have hnot_pos : ¬ 0 < ((z k - p) / (z i - p)).im := fun hp' ↦ (hp_iff.mp hp').not_gt hlt
      have hne0 : ((z k - p) / (z i - p)).im ≠ 0 := by
        intro h0
        have hp_ne : z i - p ≠ 0 := by
          intro heq
          rw [sub_eq_zero.mp heq, sub_self, zero_div, Complex.zero_im] at hp
          exact hp rfl
        have hba : z k - z i ≠ 0 := sub_ne_zero.mpr (hz.ne hik.symm)
        have hp_zi : p - z i ≠ 0 := fun h ↦ by simp [h] at hp
        have hrel : (z k - p) / (z i - p) = 1 - ((p - z i) / (z k - z i))⁻¹ := by
          rw [inv_div]; field_simp [hp_ne, hp_zi]; ring
        rw [hrel, Complex.sub_im, Complex.one_im, zero_sub, neg_eq_zero, Complex.inv_im,
          neg_div, neg_eq_zero, div_eq_zero_iff] at h0
        rcases h0 with h0 | hnsq0
        · exact hp h0
        · exact (Complex.normSq_pos.mpr (div_ne_zero hp_zi hba)).ne' hnsq0
      exact lt_of_le_of_ne (not_lt.mp hnot_pos) hne0
  rcases lt_or_gt_of_ne hw_side with hw_neg | hw_pos
  · have hw_im_neg : ((z k - w) / (z i - w)).im < 0 := (hsign_iff w hw_side).2.mpr hw_neg
    have hβ : ∠ (z i) w (z k) = -((z k - w) / (z i - w)).arg :=
      angle_eq_neg_arg_of_im_neg hw_im_neg
    have hterm : ∀ j ∈ (Finset.univ.erase i).erase k,
        (if 0 < ((w - z i) / (z k - z i)).im * ((z j - z i) / (z k - z i)).im
          then (1 : ℝ) else -1) * ∠ (z i) (z j) (z k) =
        -((z k - z j) / (z i - z j)).arg := fun j hj ↦ by
      rcases lt_or_gt_of_ne (hz_side j hj) with hj_neg | hj_pos
      · have hprod_pos : 0 < ((w - z i) / (z k - z i)).im * ((z j - z i) / (z k - z i)).im :=
          mul_pos_of_neg_of_neg hw_neg hj_neg
        have hj_im_neg : ((z k - z j) / (z i - z j)).im < 0 :=
          (hsign_iff (z j) (hz_side j hj)).2.mpr hj_neg
        rw [ite_eq_left hprod_pos, one_mul, angle_eq_neg_arg_of_im_neg hj_im_neg]
      · have hprod_not : ¬ 0 < ((w - z i) / (z k - z i)).im * ((z j - z i) / (z k - z i)).im :=
          not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg hw_neg.le hj_pos.le)
        have hj_im_pos : 0 < ((z k - z j) / (z i - z j)).im :=
          (hsign_iff (z j) (hz_side j hj)).1.mpr hj_pos
        rw [ite_eq_right hprod_not, neg_one_mul, angle_eq_arg_of_im_pos hj_im_pos]
    rw [Finset.sum_congr rfl hterm, hβ, Real.Angle.coe_add, Real.Angle.coe_neg]
    have hsum_coe : ((∑ x ∈ (Finset.univ.erase i).erase k,
        -((z k - z x) / (z i - z x)).arg : ℝ) : Real.Angle) =
        -∑ x ∈ (Finset.univ.erase i).erase k, (((z k - z x) / (z i - z x)).arg : Real.Angle) := by
      simp_rw [← Real.Angle.coe_coeHom, map_sum, map_neg, Real.Angle.coe_coeHom]
      rw [Finset.sum_neg_distrib]
    rw [hsum_coe, ← Real.Angle.neg_coe_pi]
    have hsum_eq : -(((z k - w) / (z i - w)).arg : Real.Angle) +
        -∑ x ∈ (Finset.univ.erase i).erase k, (((z k - z x) / (z i - z x)).arg : Real.Angle) +
        (π : Real.Angle) =
        -(((((z k - w) / (z i - w)).arg : Real.Angle) + (π : Real.Angle)) +
          ∑ x ∈ (Finset.univ.erase i).erase k, (((z k - z x) / (z i - z x)).arg : Real.Angle)) := by
      have hp : (π : Real.Angle) = -(π : Real.Angle) := Real.Angle.neg_coe_pi.symm
      conv_lhs => rw [hp]
      abel
    exact eq_neg_of_add_eq_zero_left (by rw [hsum_eq, harg0, neg_zero])
  · have hw_im_pos : 0 < ((z k - w) / (z i - w)).im := (hsign_iff w hw_side).1.mpr hw_pos
    have hβ : ∠ (z i) w (z k) = ((z k - w) / (z i - w)).arg := angle_eq_arg_of_im_pos hw_im_pos
    have hterm : ∀ j ∈ (Finset.univ.erase i).erase k,
        (if 0 < ((w - z i) / (z k - z i)).im * ((z j - z i) / (z k - z i)).im
          then (1 : ℝ) else -1) * ∠ (z i) (z j) (z k) =
        ((z k - z j) / (z i - z j)).arg := fun j hj ↦ by
      rcases lt_or_gt_of_ne (hz_side j hj) with hj_neg | hj_pos
      · have hprod_not : ¬ 0 < ((w - z i) / (z k - z i)).im * ((z j - z i) / (z k - z i)).im :=
          not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hw_pos.le hj_neg.le)
        have hj_im_neg : ((z k - z j) / (z i - z j)).im < 0 :=
          (hsign_iff (z j) (hz_side j hj)).2.mpr hj_neg
        rw [ite_eq_right hprod_not, neg_one_mul, angle_eq_neg_arg_of_im_neg hj_im_neg, neg_neg]
      · have hprod_pos : 0 < ((w - z i) / (z k - z i)).im * ((z j - z i) / (z k - z i)).im :=
          mul_pos hw_pos hj_pos
        have hj_im_pos : 0 < ((z k - z j) / (z i - z j)).im :=
          (hsign_iff (z j) (hz_side j hj)).1.mpr hj_pos
        rw [ite_eq_left hprod_pos, one_mul, angle_eq_arg_of_im_pos hj_im_pos]
    rw [Finset.sum_congr rfl hterm, hβ, Real.Angle.coe_add]
    have hsum_coe : ((∑ x ∈ (Finset.univ.erase i).erase k,
        ((z k - z x) / (z i - z x)).arg : ℝ) : Real.Angle) =
        ∑ x ∈ (Finset.univ.erase i).erase k, (((z k - z x) / (z i - z x)).arg : Real.Angle) := by
      simp_rw [← Real.Angle.coe_coeHom, map_sum]
    rw [hsum_coe, ← Real.Angle.neg_coe_pi]
    exact eq_neg_of_add_eq_zero_left (by
      calc (((z k - w) / (z i - w)).arg : Real.Angle) +
              ∑ x ∈ (Finset.univ.erase i).erase k, (((z k - z x) / (z i - z x)).arg : Real.Angle) +
              (π : Real.Angle)
          = ((((z k - w) / (z i - w)).arg : Real.Angle) + (π : Real.Angle)) +
              ∑ x ∈ (Finset.univ.erase i).erase k,
                (((z k - z x) / (z i - z x)).arg : Real.Angle) := by abel
        _ = 0 := harg0)

end Papers.arxiv_2403_14529
