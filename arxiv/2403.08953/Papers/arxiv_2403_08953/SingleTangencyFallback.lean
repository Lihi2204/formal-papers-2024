module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michela Mancini, John A. Christian, "On the
   Intersection of Two Conics", arXiv:2403.08953, https://arxiv.org/abs/2403.08953v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.RCLike.Sqrt
public import Papers.arxiv_2403_08953.CanonicalQuartic
public import Papers.arxiv_2403_08953.SelfPolarTriangle

/-!
# Single-Tangency Quadratic Fallback and Non-Existence of Common Self-Polar Triangles

Formalization of the single-tangency fallback in Section 3.2 of Mancini and Christian,
*On the Intersection of Two Conics*, `arXiv:2403.08953`, lines 356--365, under standard Lean axioms.

When two symmetric nonsingular conics $C_1$ and $C_2$ are tangent at a point $p_1 \in C_1 \cap C_2$,
placing $p_1$ as the infinite vertex in `canonicalParabolaFrame C₁ p₁ p₂ p₃` makes both $b_2' = 0$
and $c_2' = 0$ in $C_2' = H^\top C_2 H$, reducing `canonicalQuarticPoly C₂'` to the quadratic
`(a₂' + e₂') x'^2 + d₂' x' + f₂' = 0`. Moreover, whenever the quadratic discriminant
`d₂'^2 - 4 f₂' (a₂' + e₂')` is nonzero (i.e., the remaining intersections are not a second
tangency or 4-point contact), every eigenvector of $C_2^{-1} C_1$ maps into the hyperplane
$z' = 0$, proving that $C_1$ and $C_2$ admit no common self-polar triangle.

## Main declarations

* Quadratic reduction at a tangency point: `conicCoeffB_canonical_eq_zero_of_tangent`,
  `singleTangencyQuadraticPoly`, `canonicalQuarticPoly_eq_singleTangencyQuadraticPoly`,
  `mem_projectiveConicSet_inter_singleTangency_iff`.
* Quadratic solutions: `singleTangency_quadratic_sol_iff`, `singleTangencyPlusRoot`,
  `singleTangencyMinusRoot`, `mem_projectiveConicSet_inter_singleTangency_complex_iff`,
  `mem_projectiveConicSet_inter_osculating_iff`.
* Non-existence of a common self-polar triangle:
  `singleTangency_eigenvector_third_coord_eq_zero`,
  `singleTangency_no_common_selfPolar_triangle`.
* Compiled rational witnesses: `singleTangency_witness_rat`,
  `singleTangency_osculating_witness_rat`.

## Source correspondence

Corresponds to `template.tex`, Section 3.2 (lines 356--365):
* Non-existence of common self-polar triangle under single tangency (line 356):
  `singleTangency_eigenvector_third_coord_eq_zero`, `singleTangency_no_common_selfPolar_triangle`.
* Single-tangency canonical reduction ($b_2' = c_2' = 0$) and `\eqref{eq:quadratic}` (lines
  358--361): `conicCoeffB_canonical_eq_zero_of_tangent`, `singleTangencyQuadraticPoly`,
  `canonicalQuarticPoly_eq_singleTangencyQuadraticPoly`,
  `mem_projectiveConicSet_inter_singleTangency_iff`.
* Quadratic root formula `\eqref{eq:quadratic-sol}` (lines 362--365):
  `singleTangency_quadratic_sol_iff`, `singleTangencyPlusRoot`, `singleTangencyMinusRoot`,
  `mem_projectiveConicSet_inter_singleTangency_complex_iff`, and osculating guard
  `mem_projectiveConicSet_inter_osculating_iff`.

## Formalization Notes

None (the quadratic root formula `\eqref{eq:quadratic-sol}` tacitly assumes $a_2' + e_2' \neq 0$,
made explicit here alongside the osculating fallback `mem_projectiveConicSet_inter_osculating_iff`).
-/

@[expose] public section

open Matrix Polynomial
open scoped Matrix LinearAlgebra.Projectivization

namespace Papers.arxiv_2403_08953

/-! ### Vanishing of `b₂'` and `c₂'` Under Tangency and Quadratic Reduction -/

section TangencyQuadraticReduction

section CommRingPoly
variable {K : Type*} [CommRing K]

/-- Single-tangency quadratic polynomial `(a₂' + e₂') X^2 + d₂' X + f₂'`. -/
noncomputable def singleTangencyQuadraticPoly (C₂' : Matrix (Fin 3) (Fin 3) K) : K[X] :=
  C (conicCoeffA C₂' + conicCoeffE C₂') * X ^ 2 + C (conicCoeffD C₂') * X + C (conicCoeffF C₂')

/-- Explicit unfolding of `singleTangencyQuadraticPoly`. -/
theorem singleTangencyQuadraticPoly_def (C₂' : Matrix (Fin 3) (Fin 3) K) :
    singleTangencyQuadraticPoly C₂' =
      C (conicCoeffA C₂' + conicCoeffE C₂') * X ^ 2 +
        C (conicCoeffD C₂') * X + C (conicCoeffF C₂') := rfl

@[simp, grind =] theorem eval_singleTangencyQuadraticPoly (C₂' : Matrix (Fin 3) (Fin 3) K)
    (x' : K) :
    (singleTangencyQuadraticPoly C₂').eval x' =
      (conicCoeffA C₂' + conicCoeffE C₂') * x' ^ 2 + conicCoeffD C₂' * x' + conicCoeffF C₂' := by
  rw [singleTangencyQuadraticPoly_def]
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]

end CommRingPoly

section FieldReduction
variable {K : Type*} [Field K]

/-- When $C_1$ and $C_2$ are tangent at $p_1$ (`polarLine C₂ p₁ = α • polarLine C₁ p₁`), placing
$p_1$ as the first parabola point in `canonicalParabolaFrame C₁ p₁ p₂ p₃` yields
`conicCoeffB (Hᵀ * C₂ * H) = 0`. -/
theorem conicCoeffB_canonical_eq_zero_of_tangent (C₁ : Matrix (Fin 3) (Fin 3) K)
    {C₂ : Matrix (Fin 3) (Fin 3) K} (hC₂sym : C₂.IsSymm) (p₁ p₂ p₃ : Fin 3 → K)
    {α : K} (htan : polarLine C₂ p₁ = α • polarLine C₁ p₁) :
    conicCoeffB ((canonicalParabolaFrame C₁ p₁ p₂ p₃)ᵀ * C₂ *
      canonicalParabolaFrame C₁ p₁ p₂ p₃) = 0 := by
  let H := canonicalParabolaFrame C₁ p₁ p₂ p₃
  let C₂' := Hᵀ * C₂ * H
  have hC₂'sym : C₂'.IsSymm := by
    dsimp only [C₂', H]; rw [canonicalParabolaFrame_def]
    exact isSymm_frameHomography_conj hC₂sym _ p₁ p₂ p₃
  have h01 : C₂' 0 1 = 0 := by
    have hdot : C₂' 0 1 = dotProduct (H.mulVec ![1, 0, 0]) (C₂.mulVec (H.mulVec ![0, 1, 0])) := by
      dsimp only [C₂', H]
      simp only [Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.transpose_apply, Matrix.cons_val]
      ring
    have hHe0 : H.mulVec ![1, 0, 0] =
        homographyScalars (canonicalPole C₁ p₁ p₂) p₁ p₂ p₃ 0 • canonicalPole C₁ p₁ p₂ := by
      dsimp only [H]; rw [canonicalParabolaFrame_def]; exact frameHomography_mulVec_e0 _ p₁ p₂ p₃
    have hHe1 : H.mulVec ![0, 1, 0] =
        homographyScalars (canonicalPole C₁ p₁ p₂) p₁ p₂ p₃ 1 • p₁ := by
      dsimp only [H]; rw [canonicalParabolaFrame_def]; exact frameHomography_mulVec_e1 _ p₁ p₂ p₃
    rw [hdot, hHe0, hHe1, mulVec_smul, ← polarLine_def, htan, smul_smul, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, smul_eq_mul, dotProduct_canonicalPole_polarLine_left,
      mul_zero, mul_zero]
  rw [conicCoeffB_of_symm hC₂'sym, h01, mul_zero]

/-- At a tangency point $p_1 \in C_1 \cap C_2$ (`polarLine C₂ p₁ = α • polarLine C₁ p₁`),
`canonicalQuarticPoly (Hᵀ * C₂ * H)` collapses to `singleTangencyQuadraticPoly (Hᵀ * C₂ * H)`. -/
theorem canonicalQuarticPoly_eq_singleTangencyQuadraticPoly (h2 : (2 : K) ≠ 0)
    {C₁ : Matrix (Fin 3) (Fin 3) K} (hC₁sym : C₁.IsSymm) (hC₁det : C₁.det ≠ 0)
    {C₂ : Matrix (Fin 3) (Fin 3) K} (hC₂sym : C₂.IsSymm) {p₁ p₂ p₃ : Fin 3 → K}
    (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hp₃ : p₃ ≠ 0) (h₁ : EuclideanGeometry.IsOnConic C₁ p₁)
    (h₂ : EuclideanGeometry.IsOnConic C₁ p₂) (h₃ : EuclideanGeometry.IsOnConic C₁ p₃)
    (h₁₂ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₂ hp₂)
    (h₁₃ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₃ hp₃)
    (h₂₃ : Projectivization.mk K p₂ hp₂ ≠ Projectivization.mk K p₃ hp₃)
    (hp1_C₂ : EuclideanGeometry.IsOnConic C₂ p₁) {α : K}
    (htan : polarLine C₂ p₁ = α • polarLine C₁ p₁) :
    canonicalQuarticPoly ((canonicalParabolaFrame C₁ p₁ p₂ p₃)ᵀ * C₂ *
        canonicalParabolaFrame C₁ p₁ p₂ p₃) =
      singleTangencyQuadraticPoly ((canonicalParabolaFrame C₁ p₁ p₂ p₃)ᵀ * C₂ *
        canonicalParabolaFrame C₁ p₁ p₂ p₃) := by
  have hb0 := conicCoeffB_canonical_eq_zero_of_tangent C₁ hC₂sym p₁ p₂ p₃ htan
  have hc0 := (conicCoeffC_canonical_eq_zero_iff h2 hC₁sym hC₁det C₂ hp₁ hp₂ hp₃
    h₁ h₂ h₃ h₁₂ h₁₃ h₂₃).mpr hp1_C₂
  rw [canonicalQuarticPoly_eq_poly, singleTangencyQuadraticPoly_def, hb0, hc0, C_0, zero_mul,
    zero_mul, zero_add, zero_add]

/-- Complete projective intersection characterization under tangency at $p_1$: a point $q$ lies
on $C_1 \cap C_2$ iff $q = [p_1]$ or $q = [H [x', x'^2, 1]^\top]$ for a root $x'$ of
`(a₂' + e₂') x'^2 + d₂' x' + f₂' = 0`. -/
theorem mem_projectiveConicSet_inter_singleTangency_iff (h2 : (2 : K) ≠ 0)
    {C₁ : Matrix (Fin 3) (Fin 3) K} (hC₁sym : C₁.IsSymm) (hC₁det : C₁.det ≠ 0)
    {C₂ : Matrix (Fin 3) (Fin 3) K} (hC₂sym : C₂.IsSymm) {p₁ p₂ p₃ : Fin 3 → K}
    (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hp₃ : p₃ ≠ 0) (h₁ : EuclideanGeometry.IsOnConic C₁ p₁)
    (h₂ : EuclideanGeometry.IsOnConic C₁ p₂) (h₃ : EuclideanGeometry.IsOnConic C₁ p₃)
    (h₁₂ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₂ hp₂)
    (h₁₃ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₃ hp₃)
    (h₂₃ : Projectivization.mk K p₂ hp₂ ≠ Projectivization.mk K p₃ hp₃)
    (hp1_C₂ : EuclideanGeometry.IsOnConic C₂ p₁) {α : K}
    (htan : polarLine C₂ p₁ = α • polarLine C₁ p₁) (q : ℙ K (Fin 3 → K)) :
    let H := canonicalParabolaFrame C₁ p₁ p₂ p₃
    let C₂' := Hᵀ * C₂ * H
    q ∈ ProjectiveConicSet C₁ ∩ ProjectiveConicSet C₂ ↔
      (∃ x' : K, (conicCoeffA C₂' + conicCoeffE C₂') * x' ^ 2 + conicCoeffD C₂' * x' +
          conicCoeffF C₂' = 0 ∧
          q = Projectivization.mk K (canonicalIntersectionPoint H x')
            (canonicalIntersectionPoint_ne_zero
              (canonicalParabolaFrame_det_ne_zero h2 hC₁sym hC₁det hp₁ hp₂ hp₃ h₁ h₂ h₃
                h₁₂ h₁₃ h₂₃) x')) ∨
        q = Projectivization.mk K p₁ hp₁ := by
  intro H C₂'
  have hpoly : canonicalQuarticPoly C₂' = singleTangencyQuadraticPoly C₂' :=
    canonicalQuarticPoly_eq_singleTangencyQuadraticPoly h2 hC₁sym hC₁det hC₂sym hp₁ hp₂ hp₃
      h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ hp1_C₂ htan
  rw [mem_projectiveConicSet_inter_canonical_iff h2 hC₁sym hC₁det C₂ hp₁ hp₂ hp₃ h₁ h₂ h₃
    h₁₂ h₁₃ h₂₃]
  dsimp only [H, C₂'] at hpoly ⊢
  rw [hpoly]
  simp only [eval_singleTangencyQuadraticPoly, hp1_C₂, true_and]

/-- Quadratic formula over any field of characteristic $\ne 2$:
when $A \ne 0$ and $s^2 = d^2 - 4 f A$, $A x'^2 + d x' + f = 0$ holds iff
$x' = (-d \pm s) / (2 A)$. -/
theorem singleTangency_quadratic_sol_iff (h2 : (2 : K) ≠ 0) {A d f s : K} (hA : A ≠ 0)
    (hs : s ^ 2 = d ^ 2 - 4 * f * A) (x' : K) :
    A * x' ^ 2 + d * x' + f = 0 ↔ x' = (-d + s) / (2 * A) ∨ x' = (-d - s) / (2 * A) := by
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
  have h4A : 4 * A ≠ 0 := mul_ne_zero h4 hA
  have h2A : 2 * A ≠ 0 := mul_ne_zero h2 hA
  have hfac : (2 * A * x' + d - s) * (2 * A * x' + d + s) = 4 * A * (A * x' ^ 2 + d * x' + f) := by
    calc (2 * A * x' + d - s) * (2 * A * x' + d + s)
        = (2 * A * x' + d) ^ 2 - s ^ 2 := by ring
      _ = (2 * A * x' + d) ^ 2 - (d ^ 2 - 4 * f * A) := by rw [hs]
      _ = 4 * A * (A * x' ^ 2 + d * x' + f) := by ring
  constructor
  · intro hx
    have hmul : (2 * A * x' + d - s) * (2 * A * x' + d + s) = 0 := by rw [hfac, hx, mul_zero]
    rcases mul_eq_zero.mp hmul with h1 | h2'
    · left; exact eq_div_of_mul_eq h2A (by linear_combination h1)
    · right; exact eq_div_of_mul_eq h2A (by linear_combination h2')
  · rintro (rfl | rfl)
    · have h1 : 2 * A * ((-d + s) / (2 * A)) + d - s = 0 := by
        rw [mul_div_cancel₀ _ h2A]; ring
      exact (mul_eq_zero.mp (by rw [← hfac, h1, zero_mul])).resolve_left h4A
    · have h2' : 2 * A * ((-d - s) / (2 * A)) + d + s = 0 := by
        rw [mul_div_cancel₀ _ h2A]; ring
      exact (mul_eq_zero.mp (by rw [← hfac, h2', mul_zero])).resolve_left h4A

/-- Osculating classification (`a₂' + e₂' = 0`): when $d_2' \ne 0$ (3-point contact), the unique
remaining projective intersection point besides $[p_1]$ comes from $x' = -f_2' / d_2'$; when
$d_2' = 0$ and $f_2' \ne 0$ (4-point contact), `[p₁]` is the sole intersection point. -/
theorem mem_projectiveConicSet_inter_osculating_iff (h2 : (2 : K) ≠ 0)
    {C₁ : Matrix (Fin 3) (Fin 3) K} (hC₁sym : C₁.IsSymm) (hC₁det : C₁.det ≠ 0)
    {C₂ : Matrix (Fin 3) (Fin 3) K} (hC₂sym : C₂.IsSymm) {p₁ p₂ p₃ : Fin 3 → K}
    (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hp₃ : p₃ ≠ 0) (h₁ : EuclideanGeometry.IsOnConic C₁ p₁)
    (h₂ : EuclideanGeometry.IsOnConic C₁ p₂) (h₃ : EuclideanGeometry.IsOnConic C₁ p₃)
    (h₁₂ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₂ hp₂)
    (h₁₃ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₃ hp₃)
    (h₂₃ : Projectivization.mk K p₂ hp₂ ≠ Projectivization.mk K p₃ hp₃)
    (hp1_C₂ : EuclideanGeometry.IsOnConic C₂ p₁) {α : K}
    (htan : polarLine C₂ p₁ = α • polarLine C₁ p₁)
    (hae : conicCoeffA ((canonicalParabolaFrame C₁ p₁ p₂ p₃)ᵀ * C₂ *
        canonicalParabolaFrame C₁ p₁ p₂ p₃) +
      conicCoeffE ((canonicalParabolaFrame C₁ p₁ p₂ p₃)ᵀ * C₂ *
        canonicalParabolaFrame C₁ p₁ p₂ p₃) = 0)
    (q : ℙ K (Fin 3 → K)) :
    let H := canonicalParabolaFrame C₁ p₁ p₂ p₃
    let C₂' := Hᵀ * C₂ * H
    q ∈ ProjectiveConicSet C₁ ∩ ProjectiveConicSet C₂ ↔
      (conicCoeffD C₂' ≠ 0 ∧ q = Projectivization.mk K
          (canonicalIntersectionPoint H (-conicCoeffF C₂' / conicCoeffD C₂'))
          (canonicalIntersectionPoint_ne_zero
            (canonicalParabolaFrame_det_ne_zero h2 hC₁sym hC₁det hp₁ hp₂ hp₃ h₁ h₂ h₃
              h₁₂ h₁₃ h₂₃) _)) ∨
        (conicCoeffD C₂' = 0 ∧ conicCoeffF C₂' = 0 ∧
          ∃ x' : K, q = Projectivization.mk K (canonicalIntersectionPoint H x')
            (canonicalIntersectionPoint_ne_zero
              (canonicalParabolaFrame_det_ne_zero h2 hC₁sym hC₁det hp₁ hp₂ hp₃ h₁ h₂ h₃
                h₁₂ h₁₃ h₂₃) _)) ∨
        q = Projectivization.mk K p₁ hp₁ := by
  intro H C₂'
  have hm := mem_projectiveConicSet_inter_singleTangency_iff h2 hC₁sym hC₁det hC₂sym hp₁ hp₂ hp₃
    h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ hp1_C₂ htan q
  dsimp only at hm
  rw [hm]
  dsimp only [H, C₂']
  simp only [hae, zero_mul, zero_add]
  constructor
  · rintro (⟨x', hx', rfl⟩ | rfl)
    · by_cases hd : conicCoeffD C₂' = 0
      · have hf : conicCoeffF C₂' = 0 := by
          change conicCoeffD C₂' * x' + conicCoeffF C₂' = 0 at hx'
          simpa [hd] using hx'
        exact Or.inr (Or.inl ⟨hd, hf, x', rfl⟩)
      · have hx_eq : x' = -conicCoeffF C₂' / conicCoeffD C₂' :=
          eq_div_of_mul_eq hd (by linear_combination hx')
        exact Or.inl ⟨hd, by subst hx_eq; rfl⟩
    · exact Or.inr (Or.inr rfl)
  · rintro (⟨hd, rfl⟩ | ⟨hd, hf, x', rfl⟩ | rfl)
    · left; refine ⟨-conicCoeffF C₂' / conicCoeffD C₂', ?_, rfl⟩
      rw [mul_div_cancel₀ _ hd]; ring
    · left; exact ⟨x', by simp [hd, hf], rfl⟩
    · right; rfl

end FieldReduction

section ComplexSingleTangency

private lemma complex_sqrt_sq (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [sqrt_eq_exp hz, ← Complex.exp_nat_mul]; push_cast
    rw [show (2 : ℂ) * (Complex.log z / 2) = Complex.log z by ring, Complex.exp_log hz]

/-- Complex plus-branch root
$(-d_2' + \sqrt{d_2'^2 - 4 f_2' (a_2' + e_2')}) / (2 (a_2' + e_2'))$ for a conic matrix `C₂'`. -/
noncomputable def singleTangencyPlusRoot (C₂' : Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
  (-conicCoeffD C₂' + Complex.sqrt (conicCoeffD C₂' ^ 2 -
    4 * conicCoeffF C₂' * (conicCoeffA C₂' + conicCoeffE C₂'))) /
      (2 * (conicCoeffA C₂' + conicCoeffE C₂'))

/-- Explicit unfolding of `singleTangencyPlusRoot`. -/
theorem singleTangencyPlusRoot_def (C₂' : Matrix (Fin 3) (Fin 3) ℂ) :
    singleTangencyPlusRoot C₂' =
      (-conicCoeffD C₂' + Complex.sqrt (conicCoeffD C₂' ^ 2 -
        4 * conicCoeffF C₂' * (conicCoeffA C₂' + conicCoeffE C₂'))) /
          (2 * (conicCoeffA C₂' + conicCoeffE C₂')) := rfl

/-- Complex minus-branch root
$(-d_2' - \sqrt{d_2'^2 - 4 f_2' (a_2' + e_2')}) / (2 (a_2' + e_2'))$ for a conic matrix `C₂'`. -/
noncomputable def singleTangencyMinusRoot (C₂' : Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
  (-conicCoeffD C₂' - Complex.sqrt (conicCoeffD C₂' ^ 2 -
    4 * conicCoeffF C₂' * (conicCoeffA C₂' + conicCoeffE C₂'))) /
      (2 * (conicCoeffA C₂' + conicCoeffE C₂'))

/-- Explicit unfolding of `singleTangencyMinusRoot`. -/
theorem singleTangencyMinusRoot_def (C₂' : Matrix (Fin 3) (Fin 3) ℂ) :
    singleTangencyMinusRoot C₂' =
      (-conicCoeffD C₂' - Complex.sqrt (conicCoeffD C₂' ^ 2 -
        4 * conicCoeffF C₂' * (conicCoeffA C₂' + conicCoeffE C₂'))) /
          (2 * (conicCoeffA C₂' + conicCoeffE C₂')) := rfl

/-- Complete complex intersection set under tangency at $p_1$ when $a_2' + e_2' \ne 0$:
`ProjectiveConicSet C₁ ∩ ProjectiveConicSet C₂` equals the set consisting of `[p₁]` and the lifts of
`singleTangencyPlusRoot C₂'` and `singleTangencyMinusRoot C₂'`. -/
theorem mem_projectiveConicSet_inter_singleTangency_complex_iff
    {C₁ : Matrix (Fin 3) (Fin 3) ℂ} (hC₁sym : C₁.IsSymm) (hC₁det : C₁.det ≠ 0)
    {C₂ : Matrix (Fin 3) (Fin 3) ℂ} (hC₂sym : C₂.IsSymm) {p₁ p₂ p₃ : Fin 3 → ℂ}
    (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hp₃ : p₃ ≠ 0) (h₁ : EuclideanGeometry.IsOnConic C₁ p₁)
    (h₂ : EuclideanGeometry.IsOnConic C₁ p₂) (h₃ : EuclideanGeometry.IsOnConic C₁ p₃)
    (h₁₂ : Projectivization.mk ℂ p₁ hp₁ ≠ Projectivization.mk ℂ p₂ hp₂)
    (h₁₃ : Projectivization.mk ℂ p₁ hp₁ ≠ Projectivization.mk ℂ p₃ hp₃)
    (h₂₃ : Projectivization.mk ℂ p₂ hp₂ ≠ Projectivization.mk ℂ p₃ hp₃)
    (hp1_C₂ : EuclideanGeometry.IsOnConic C₂ p₁) {α : ℂ}
    (htan : polarLine C₂ p₁ = α • polarLine C₁ p₁)
    (hae : conicCoeffA ((canonicalParabolaFrame C₁ p₁ p₂ p₃)ᵀ * C₂ *
        canonicalParabolaFrame C₁ p₁ p₂ p₃) +
      conicCoeffE ((canonicalParabolaFrame C₁ p₁ p₂ p₃)ᵀ * C₂ *
        canonicalParabolaFrame C₁ p₁ p₂ p₃) ≠ 0)
    (q : ℙ ℂ (Fin 3 → ℂ)) :
    let H := canonicalParabolaFrame C₁ p₁ p₂ p₃
    let C₂' := Hᵀ * C₂ * H
    let hH := canonicalParabolaFrame_det_ne_zero (by norm_num) hC₁sym hC₁det hp₁ hp₂ hp₃ h₁ h₂ h₃
      h₁₂ h₁₃ h₂₃
    q ∈ ProjectiveConicSet C₁ ∩ ProjectiveConicSet C₂ ↔
      q = Projectivization.mk ℂ p₁ hp₁ ∨
      q = Projectivization.mk ℂ (canonicalIntersectionPoint H (singleTangencyPlusRoot C₂'))
        (canonicalIntersectionPoint_ne_zero hH _) ∨
      q = Projectivization.mk ℂ (canonicalIntersectionPoint H (singleTangencyMinusRoot C₂'))
        (canonicalIntersectionPoint_ne_zero hH _) := by
  intro H C₂' hH
  have hmem := mem_projectiveConicSet_inter_singleTangency_iff (by norm_num) hC₁sym hC₁det hC₂sym
    hp₁ hp₂ hp₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ hp1_C₂ htan q
  dsimp only at hmem
  rw [hmem]
  have hsol : ∀ x' : ℂ,
      (conicCoeffA C₂' + conicCoeffE C₂') * x' ^ 2 + conicCoeffD C₂' * x' + conicCoeffF C₂' = 0 ↔
        x' = singleTangencyPlusRoot C₂' ∨ x' = singleTangencyMinusRoot C₂' := fun x' ↦ by
    rw [singleTangencyPlusRoot_def, singleTangencyMinusRoot_def]
    exact singleTangency_quadratic_sol_iff (by norm_num) hae (complex_sqrt_sq _) x'
  constructor
  · rintro (⟨x', hx', rfl⟩ | rfl)
    · rcases (hsol x').mp hx' with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
  · rintro (rfl | rfl | rfl)
    · exact Or.inr rfl
    · exact Or.inl ⟨singleTangencyPlusRoot C₂', (hsol _).mpr (Or.inl rfl), rfl⟩
    · exact Or.inl ⟨singleTangencyMinusRoot C₂', (hsol _).mpr (Or.inr rfl), rfl⟩

end ComplexSingleTangency

end TangencyQuadraticReduction

/-! ### Non-Existence of Common Self-Polar Triangles Under Single Tangency -/

section NoCommonSelfPolarTriangle

variable {K : Type*} [Field K]

private lemma singleTangency_transformed_eigenvector_z_eq_zero_aux
    {C₁' C₂' : Matrix (Fin 3) (Fin 3) K} (hC₂' : C₂'.IsSymm)
    {μ : K} (hμ : μ ≠ 0) (hC₁' : C₁' = μ • canonicalParabolaMatrix)
    (hb0 : conicCoeffB C₂' = 0) (hc0 : conicCoeffC C₂' = 0)
    (hdisc : conicCoeffD C₂' ^ 2 - 4 * conicCoeffF C₂' * (conicCoeffA C₂' + conicCoeffE C₂') ≠ 0)
    (h2 : (2 : K) ≠ 0) {ν : K} {r : Fin 3 → K} (hr : C₁'.mulVec r = ν • C₂'.mulVec r) :
    r 2 = 0 := by
  have h01 : C₂' 0 1 = 0 := by
    rw [conicCoeffB_of_symm hC₂'] at hb0
    exact (mul_eq_zero.mp hb0).resolve_left h2
  have h10 : C₂' 1 0 = 0 := (hC₂'.apply 0 1).trans h01
  have h11 : C₂' 1 1 = 0 := by simpa [conicCoeffC_def] using hc0
  have he : conicCoeffE C₂' = 2 * C₂' 1 2 := conicCoeffE_of_symm hC₂'
  have hd : conicCoeffD C₂' = 2 * C₂' 0 2 := conicCoeffD_of_symm hC₂'
  have ha : conicCoeffA C₂' = C₂' 0 0 := conicCoeffA_def C₂'
  have hf : conicCoeffF C₂' = C₂' 2 2 := conicCoeffF_def C₂'
  have hr0 := congrFun hr 0
  have hr1 := congrFun hr 1
  have hr2 := congrFun hr 2
  rw [hC₁', smul_mulVec, canonicalParabolaMatrix_def] at hr0 hr1 hr2
  simp only [mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val,
    Pi.smul_apply, smul_eq_mul, h01, h10, h11, hC₂'.apply 0 2, hC₂'.apply 1 2] at hr0 hr1 hr2
  have hrow1 : (μ + ν * C₂' 1 2) * r 2 = 0 := by linear_combination -hr1
  by_cases hfac : μ + ν * C₂' 1 2 = 0
  · have hνe : ν * C₂' 1 2 = -μ := eq_neg_of_add_eq_zero_right hfac
    have h0' : 2 * μ * r 0 = ν * (C₂' 0 0 * r 0 + C₂' 0 2 * r 2) := by linear_combination hr0
    have he0 : μ * (2 * (C₂' 0 0 + 2 * C₂' 1 2) * r 0 + 2 * C₂' 0 2 * r 2) = 0 := by
      calc μ * (2 * (C₂' 0 0 + 2 * C₂' 1 2) * r 0 + 2 * C₂' 0 2 * r 2)
          = 2 * C₂' 1 2 * (2 * μ * r 0) +
              (-(-μ)) * (2 * C₂' 0 0 * r 0 + 2 * C₂' 0 2 * r 2) := by ring
        _ = 2 * C₂' 1 2 * (ν * (C₂' 0 0 * r 0 + C₂' 0 2 * r 2)) +
              (-(ν * C₂' 1 2)) * (2 * C₂' 0 0 * r 0 + 2 * C₂' 0 2 * r 2) := by rw [h0', hνe]
        _ = 0 := by ring
    have h2' : ν * (C₂' 0 2 * r 0 + C₂' 2 2 * r 2) = -(μ + ν * C₂' 1 2) * r 1 := by
      linear_combination -hr2
    rw [hfac, neg_zero, zero_mul] at h2'
    have he2 : μ * (2 * (2 * C₂' 0 2) * r 0 + 4 * C₂' 2 2 * r 2) = 0 := by
      calc μ * (2 * (2 * C₂' 0 2) * r 0 + 4 * C₂' 2 2 * r 2)
          = -4 * (-μ) * (C₂' 0 2 * r 0 + C₂' 2 2 * r 2) := by ring
        _ = -4 * C₂' 1 2 * (ν * (C₂' 0 2 * r 0 + C₂' 2 2 * r 2)) := by rw [← hνe]; ring
        _ = 0 := by rw [h2', mul_zero]
    have hlin0 : 2 * (C₂' 0 0 + 2 * C₂' 1 2) * r 0 + 2 * C₂' 0 2 * r 2 = 0 :=
      (mul_eq_zero.mp he0).resolve_left hμ
    have hlin2 : 2 * C₂' 0 2 * r 0 + 2 * C₂' 2 2 * r 2 = 0 := by
      have h' := (mul_eq_zero.mp he2).resolve_left hμ
      exact (mul_eq_zero.mp (show 2 * (2 * C₂' 0 2 * r 0 + 2 * C₂' 2 2 * r 2) = 0 by
        linear_combination h')).resolve_left h2
    have hdiscr : (conicCoeffD C₂' ^ 2 -
        4 * conicCoeffF C₂' * (conicCoeffA C₂' + conicCoeffE C₂')) * r 2 = 0 := by
      rw [hd, hf, ha, he]
      linear_combination 2 * C₂' 0 2 * hlin0 - 2 * (C₂' 0 0 + 2 * C₂' 1 2) * hlin2
    exact (mul_eq_zero.mp hdiscr).resolve_left hdisc
  · exact (mul_eq_zero.mp hrow1).resolve_left hfac

/-- Under single tangency at $p_1$ with nonzero residual quadratic discriminant
`d₂'^2 - 4 f₂' (a₂' + e₂') ≠ 0`, every transformed eigenvector `r` (`C₁' *ᵥ r = ν • (C₂' *ᵥ r)`)
lies in the hyperplane `r 2 = 0`. -/
theorem singleTangency_eigenvector_third_coord_eq_zero (h2 : (2 : K) ≠ 0)
    {C₁ : Matrix (Fin 3) (Fin 3) K} (hC₁sym : C₁.IsSymm) (hC₁det : C₁.det ≠ 0)
    {C₂ : Matrix (Fin 3) (Fin 3) K} (hC₂sym : C₂.IsSymm) {p₁ p₂ p₃ : Fin 3 → K}
    (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hp₃ : p₃ ≠ 0) (h₁ : EuclideanGeometry.IsOnConic C₁ p₁)
    (h₂ : EuclideanGeometry.IsOnConic C₁ p₂) (h₃ : EuclideanGeometry.IsOnConic C₁ p₃)
    (h₁₂ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₂ hp₂)
    (h₁₃ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₃ hp₃)
    (h₂₃ : Projectivization.mk K p₂ hp₂ ≠ Projectivization.mk K p₃ hp₃)
    (hp1_C₂ : EuclideanGeometry.IsOnConic C₂ p₁) {α : K}
    (htan : polarLine C₂ p₁ = α • polarLine C₁ p₁)
    (hdisc : conicCoeffD ((canonicalParabolaFrame C₁ p₁ p₂ p₃)ᵀ * C₂ *
        canonicalParabolaFrame C₁ p₁ p₂ p₃) ^ 2 -
      4 * conicCoeffF ((canonicalParabolaFrame C₁ p₁ p₂ p₃)ᵀ * C₂ *
        canonicalParabolaFrame C₁ p₁ p₂ p₃) *
      (conicCoeffA ((canonicalParabolaFrame C₁ p₁ p₂ p₃)ᵀ * C₂ *
        canonicalParabolaFrame C₁ p₁ p₂ p₃) +
       conicCoeffE ((canonicalParabolaFrame C₁ p₁ p₂ p₃)ᵀ * C₂ *
        canonicalParabolaFrame C₁ p₁ p₂ p₃)) ≠ 0)
    {ν : K} {r : Fin 3 → K}
    (hr : ((canonicalParabolaFrame C₁ p₁ p₂ p₃)ᵀ * C₁ *
        canonicalParabolaFrame C₁ p₁ p₂ p₃).mulVec r =
      ν • ((canonicalParabolaFrame C₁ p₁ p₂ p₃)ᵀ * C₂ *
        canonicalParabolaFrame C₁ p₁ p₂ p₃).mulVec r) :
    r 2 = 0 := by
  let H := canonicalParabolaFrame C₁ p₁ p₂ p₃
  obtain ⟨hμ, _, hcong⟩ :=
    canonicalParabola_congruence h2 hC₁sym hC₁det hp₁ hp₂ hp₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃
  have hC₂'sym : (Hᵀ * C₂ * H).IsSymm := by
    dsimp only [H]; rw [canonicalParabolaFrame_def]
    exact isSymm_frameHomography_conj hC₂sym _ _ _ _
  exact singleTangency_transformed_eigenvector_z_eq_zero_aux hC₂'sym hμ hcong
    (conicCoeffB_canonical_eq_zero_of_tangent C₁ hC₂sym p₁ p₂ p₃ htan)
    ((conicCoeffC_canonical_eq_zero_iff h2 hC₁sym hC₁det C₂ hp₁ hp₂ hp₃ h₁ h₂ h₃
      h₁₂ h₁₃ h₂₃).mpr hp1_C₂)
    hdisc h2 hr

/-- **Non-existence of a common self-polar triangle under single tangency**: if symmetric
nonsingular conics $C_1$ and $C_2$ are tangent at $p_1$ with nonzero residual quadratic
discriminant `d₂'^2 - 4 f₂' (a₂' + e₂') ≠ 0`, then $C_1$ and $C_2$ admit no common self-polar
triangle. -/
theorem singleTangency_no_common_selfPolar_triangle (h2 : (2 : K) ≠ 0)
    {C₁ : Matrix (Fin 3) (Fin 3) K} (hC₁sym : C₁.IsSymm) (hC₁det : C₁.det ≠ 0)
    {C₂ : Matrix (Fin 3) (Fin 3) K} (hC₂sym : C₂.IsSymm) (hC₂det : C₂.det ≠ 0)
    {p₁ p₂ p₃ : Fin 3 → K} (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hp₃ : p₃ ≠ 0)
    (h₁ : EuclideanGeometry.IsOnConic C₁ p₁) (h₂ : EuclideanGeometry.IsOnConic C₁ p₂)
    (h₃ : EuclideanGeometry.IsOnConic C₁ p₃)
    (h₁₂ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₂ hp₂)
    (h₁₃ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₃ hp₃)
    (h₂₃ : Projectivization.mk K p₂ hp₂ ≠ Projectivization.mk K p₃ hp₃)
    (hp1_C₂ : EuclideanGeometry.IsOnConic C₂ p₁) {α : K}
    (htan : polarLine C₂ p₁ = α • polarLine C₁ p₁)
    (hdisc : conicCoeffD ((canonicalParabolaFrame C₁ p₁ p₂ p₃)ᵀ * C₂ *
        canonicalParabolaFrame C₁ p₁ p₂ p₃) ^ 2 -
      4 * conicCoeffF ((canonicalParabolaFrame C₁ p₁ p₂ p₃)ᵀ * C₂ *
        canonicalParabolaFrame C₁ p₁ p₂ p₃) *
      (conicCoeffA ((canonicalParabolaFrame C₁ p₁ p₂ p₃)ᵀ * C₂ *
        canonicalParabolaFrame C₁ p₁ p₂ p₃) +
       conicCoeffE ((canonicalParabolaFrame C₁ p₁ p₂ p₃)ᵀ * C₂ *
        canonicalParabolaFrame C₁ p₁ p₂ p₃)) ≠ 0) :
    ¬ ∃ q₀ q₁ q₂ : Fin 3 → K,
        IsSelfPolarTriangle C₁ q₀ q₁ q₂ ∧ IsSelfPolarTriangle C₂ q₀ q₁ q₂ := by
  rintro ⟨q₀, q₁, q₂, hq₁, hq₂⟩
  let H := canonicalParabolaFrame C₁ p₁ p₂ p₃
  have hHdet : H.det ≠ 0 :=
    canonicalParabolaFrame_det_ne_zero h2 hC₁sym hC₁det hp₁ hp₂ hp₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃
  let r₀ := H⁻¹.mulVec q₀; let r₁ := H⁻¹.mulVec q₁; let r₂ := H⁻¹.mulVec q₂
  have hntc := canonical_noThreeCollinear4 h2 hC₁sym hC₁det hp₁ hp₂ hp₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃
  have hqr : ∀ C : Matrix (Fin 3) (Fin 3) K, IsSelfPolarTriangle C q₀ q₁ q₂ →
      IsSelfPolarTriangle (Hᵀ * C * H) r₀ r₁ r₂ := fun C hC ↦ by
    rw [← isSelfPolarTriangle_mulVec_iff C hHdet,
      show H.mulVec r₀ = q₀ by
        dsimp only [r₀, H]; rw [canonicalParabolaFrame_def]
        exact frameHomography_mulVec_inv_mulVec hntc q₀,
      show H.mulVec r₁ = q₁ by
        dsimp only [r₁, H]; rw [canonicalParabolaFrame_def]
        exact frameHomography_mulVec_inv_mulVec hntc q₁,
      show H.mulVec r₂ = q₂ by
        dsimp only [r₂, H]; rw [canonicalParabolaFrame_def]
        exact frameHomography_mulVec_inv_mulVec hntc q₂]
    exact hC
  have hC₁'sym : (Hᵀ * C₁ * H).IsSymm := by
    dsimp only [H]; rw [canonicalParabolaFrame_def]
    exact isSymm_frameHomography_conj hC₁sym _ _ _ _
  have hC₂'sym : (Hᵀ * C₂ * H).IsSymm := by
    dsimp only [H]; rw [canonicalParabolaFrame_def]
    exact isSymm_frameHomography_conj hC₂sym _ _ _ _
  have hC₂'det : (Hᵀ * C₂ * H).det ≠ 0 := by
    dsimp only [H]; rw [canonicalParabolaFrame_def]
    exact det_frameHomography_conj_ne_zero hC₂det hntc
  have hr_sp1 := hqr C₁ hq₁
  have hr_sp2 := hqr C₂ hq₂
  obtain ⟨ν₀, ν₁, ν₂, he0, he1, he2, _⟩ :=
    common_selfPolar_eigenvector_eq hC₁'sym hC₂'sym hC₂'det hr_sp1 hr_sp2
  have hz0 : r₀ 2 = 0 := singleTangency_eigenvector_third_coord_eq_zero h2 hC₁sym hC₁det hC₂sym
    hp₁ hp₂ hp₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ hp1_C₂ htan hdisc he0
  have hz1 : r₁ 2 = 0 := singleTangency_eigenvector_third_coord_eq_zero h2 hC₁sym hC₁det hC₂sym
    hp₁ hp₂ hp₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ hp1_C₂ htan hdisc he1
  have hz2 : r₂ 2 = 0 := singleTangency_eigenvector_third_coord_eq_zero h2 hC₁sym hC₁det hC₂sym
    hp₁ hp₂ hp₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ hp1_C₂ htan hdisc he2
  exact hr_sp1.det_ne_zero (by rw [det_vec3, hz0, hz1, hz2]; ring)

end NoCommonSelfPolarTriangle

/-! ### Compiled Rational Single-Tangency and Osculating Witnesses -/

section Witnesses

private lemma parabola_points_setup :
    let C₁ : Matrix (Fin 3) (Fin 3) ℚ := canonicalParabolaMatrix
    let p₁ : Fin 3 → ℚ := ![0, 1, 0]
    let p₂ : Fin 3 → ℚ := ![0, 0, 1]
    let p₃ : Fin 3 → ℚ := ![1, 1, 1]
    C₁.IsSymm ∧ C₁.det ≠ 0 ∧ p₁ ≠ 0 ∧ p₂ ≠ 0 ∧ p₃ ≠ 0 ∧
      EuclideanGeometry.IsOnConic C₁ p₁ ∧ EuclideanGeometry.IsOnConic C₁ p₂ ∧
      EuclideanGeometry.IsOnConic C₁ p₃ ∧
      Projectivization.mk ℚ p₁ (by simp [p₁]) ≠ Projectivization.mk ℚ p₂ (by simp [p₂]) ∧
      Projectivization.mk ℚ p₁ (by simp [p₁]) ≠ Projectivization.mk ℚ p₃ (by simp [p₃]) ∧
      Projectivization.mk ℚ p₂ (by simp [p₂]) ≠ Projectivization.mk ℚ p₃ (by simp [p₃]) ∧
      canonicalParabolaFrame C₁ p₁ p₂ p₃ = 1 := by
  intro C₁ p₁ p₂ p₃
  have hp₁ : p₁ ≠ 0 := by simp [p₁]
  have hp₂ : p₂ ≠ 0 := by simp [p₂]
  have hp₃ : p₃ ≠ 0 := by simp [p₃]
  have hsym : C₁.IsSymm := canonicalParabolaMatrix_isSymm
  have hdet : C₁.det ≠ 0 := canonicalParabolaMatrix_det_ne_zero (by norm_num)
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  have hon1 : EuclideanGeometry.IsOnConic C₁ p₁ := by
    rw [isOnConic_canonicalParabolaMatrix_iff_eq h2]; norm_num [p₁]
  have hon2 : EuclideanGeometry.IsOnConic C₁ p₂ := by
    rw [isOnConic_canonicalParabolaMatrix_iff_eq h2]; norm_num [p₂]
  have hon3 : EuclideanGeometry.IsOnConic C₁ p₃ := by
    rw [isOnConic_canonicalParabolaMatrix_iff_eq h2]; norm_num [p₃]
  have h12 : Projectivization.mk ℚ p₁ hp₁ ≠ Projectivization.mk ℚ p₂ hp₂ :=
    (mk_ne_mk_iff_cross_ne_zero _ _).mpr fun hc ↦ by simpa [p₁, p₂, cross_apply] using congrFun hc 0
  have h13 : Projectivization.mk ℚ p₁ hp₁ ≠ Projectivization.mk ℚ p₃ hp₃ :=
    (mk_ne_mk_iff_cross_ne_zero _ _).mpr fun hc ↦ by simpa [p₁, p₃, cross_apply] using congrFun hc 0
  have h23 : Projectivization.mk ℚ p₂ hp₂ ≠ Projectivization.mk ℚ p₃ hp₃ :=
    (mk_ne_mk_iff_cross_ne_zero _ _).mpr fun hc ↦ by simpa [p₂, p₃, cross_apply] using congrFun hc 1
  have hpole : canonicalPole C₁ p₁ p₂ = ![-1, 0, 0] := by
    ext i; fin_cases i <;>
      simp [C₁, p₁, p₂, canonicalPole_def, polarLine_def, canonicalParabolaMatrix_def, cross_apply]
  have hlam : homographyScalars (canonicalPole C₁ p₁ p₂) p₁ p₂ p₃ = ![-1, 1, 1] := by
    have h012 : Matrix.det ![canonicalPole C₁ p₁ p₂, p₁, p₂] ≠ 0 := by
      rw [hpole, det_vec3]; norm_num [p₁, p₂]
    refine (eq_homographyScalars_of_mulVec_eq h012 ?_).symm
    rw [hpole, mulVec_transpose_of_cols]; ext i; fin_cases i <;> norm_num [p₁, p₂, p₃]
  have hH : canonicalParabolaFrame C₁ p₁ p₂ p₃ = 1 := by
    rw [canonicalParabolaFrame_def, frameHomography_def, hlam, hpole]
    ext i j; fin_cases i <;> fin_cases j <;> simp [p₁, p₂]
  exact ⟨hsym, hdet, hp₁, hp₂, hp₃, hon1, hon2, hon3, h12, h13, h23, hH⟩

/-- Concrete rational witness of the single-tangency quadratic fallback:
$C_1 = 2(x^2 - y z)$ and $C_2 = 10 x^2 - 6 x z - 8 y z + 4 z^2$ are tangent at
$p_1 = [0, 1, 0]$, intersect at the two additional points $[1, 1, 1]$ and $[2, 4, 1]$ from the
quadratic fallback, and admit no common self-polar triangle. -/
theorem singleTangency_witness_rat :
    let C₁ : Matrix (Fin 3) (Fin 3) ℚ := canonicalParabolaMatrix
    let C₂ : Matrix (Fin 3) (Fin 3) ℚ := conicMatrix 10 0 0 (-6) (-8) 4
    let p₁ : Fin 3 → ℚ := ![0, 1, 0]
    C₁.IsSymm ∧ C₁.det ≠ 0 ∧ C₂.IsSymm ∧ C₂.det ≠ 0 ∧
      EuclideanGeometry.IsOnConic C₁ p₁ ∧ EuclideanGeometry.IsOnConic C₂ p₁ ∧
      polarLine C₂ p₁ = (4 : ℚ) • polarLine C₁ p₁ ∧
      conicCoeffB C₂ = 0 ∧ conicCoeffC C₂ = 0 ∧
      (∀ q : ℙ ℚ (Fin 3 → ℚ), q ∈ ProjectiveConicSet C₁ ∩ ProjectiveConicSet C₂ ↔
        q = Projectivization.mk ℚ ![1, 1, 1] (by simp) ∨
        q = Projectivization.mk ℚ ![2, 4, 1] (by simp) ∨
        q = Projectivization.mk ℚ p₁ (by simp [p₁])) ∧
      ¬ ∃ q₀ q₁ q₂ : Fin 3 → ℚ,
        IsSelfPolarTriangle C₁ q₀ q₁ q₂ ∧ IsSelfPolarTriangle C₂ q₀ q₁ q₂ := by
  intro C₁ C₂ p₁
  obtain ⟨hsym₁, hdet₁, hp₁, hp₂, hp₃, hon1, hon2, hon3, h12, h13, h23, hH⟩ :=
    parabola_points_setup
  have hsym₂ : C₂.IsSymm := conicMatrix_isSymm _ _ _ _ _ _
  have hdet₂ : C₂.det ≠ 0 := by dsimp only [C₂]; rw [conicMatrix_def, det_fin_three]; norm_num
  have hon_C₂ : EuclideanGeometry.IsOnConic C₂ p₁ := by
    rw [EuclideanGeometry.isOnConic_iff]
    simp [C₂, p₁, conicMatrix_def, mulVec, dotProduct, Fin.sum_univ_three]
  have htan : polarLine C₂ p₁ = (4 : ℚ) • polarLine C₁ p₁ := by
    ext i; fin_cases i <;>
      simp [C₁, C₂, p₁, polarLine_def, canonicalParabolaMatrix_def, conicMatrix_def, mulVec]
    norm_num
  have hC2eq : (canonicalParabolaFrame C₁ p₁ ![0, 0, 1] ![1, 1, 1])ᵀ * C₂ *
      canonicalParabolaFrame C₁ p₁ ![0, 0, 1] ![1, 1, 1] = C₂ := by
    rw [show canonicalParabolaFrame C₁ p₁ ![0, 0, 1] ![1, 1, 1] = 1 from hH,
      Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  have hdisc : conicCoeffD ((canonicalParabolaFrame C₁ p₁ ![0, 0, 1] ![1, 1, 1])ᵀ * C₂ *
        canonicalParabolaFrame C₁ p₁ ![0, 0, 1] ![1, 1, 1]) ^ 2 -
      4 * conicCoeffF ((canonicalParabolaFrame C₁ p₁ ![0, 0, 1] ![1, 1, 1])ᵀ * C₂ *
        canonicalParabolaFrame C₁ p₁ ![0, 0, 1] ![1, 1, 1]) *
      (conicCoeffA ((canonicalParabolaFrame C₁ p₁ ![0, 0, 1] ![1, 1, 1])ᵀ * C₂ *
        canonicalParabolaFrame C₁ p₁ ![0, 0, 1] ![1, 1, 1]) +
       conicCoeffE ((canonicalParabolaFrame C₁ p₁ ![0, 0, 1] ![1, 1, 1])ᵀ * C₂ *
        canonicalParabolaFrame C₁ p₁ ![0, 0, 1] ![1, 1, 1])) ≠ 0 := by
    rw [hC2eq, conicCoeffA_def, conicCoeffD_of_symm hsym₂, conicCoeffE_of_symm hsym₂,
      conicCoeffF_def]
    dsimp only [C₂]; rw [conicMatrix_def]; norm_num
  have hpt : ∀ x' : ℚ, Projectivization.mk ℚ (canonicalIntersectionPoint
      (canonicalParabolaFrame C₁ p₁ ![0, 0, 1] ![1, 1, 1]) x')
      (canonicalIntersectionPoint_ne_zero
        (canonicalParabolaFrame_det_ne_zero (by norm_num) hsym₁ hdet₁ hp₁ hp₂ hp₃
          hon1 hon2 hon3 h12 h13 h23) x') =
      Projectivization.mk ℚ ![x', x' ^ 2, 1] (by simp) := fun x' ↦
    (Projectivization.mk_eq_mk_iff _ _ _ _ _).mpr ⟨1, by
      simp [canonicalIntersectionPoint_def,
        show canonicalParabolaFrame C₁ p₁ ![0, 0, 1] ![1, 1, 1] = 1 from hH]⟩
  have hcoeff : ∀ x' : ℚ,
      (conicCoeffA C₂ + conicCoeffE C₂) * x' ^ 2 + conicCoeffD C₂ * x' + conicCoeffF C₂ = 0 ↔
        x' = 1 ∨ x' = 2 := fun x' ↦ by
    rw [conicCoeffA_def, conicCoeffD_of_symm hsym₂, conicCoeffE_of_symm hsym₂, conicCoeffF_def]
    dsimp only [C₂]; rw [conicMatrix_def]
    simp only [Matrix.of_apply, Matrix.cons_val]
    rw [show (10 + 2 * (-8 / 2)) * x' ^ 2 + 2 * (-6 / 2) * x' + 4 =
      (2 : ℚ) * x' ^ 2 + (-6) * x' + 4 by ring]
    rw [singleTangency_quadratic_sol_iff (by norm_num) (A := (2 : ℚ)) (d := -6) (f := 4)
      (by norm_num) (s := 2) (by norm_num) x']
    norm_num
    tauto
  have hinter : ∀ q : ℙ ℚ (Fin 3 → ℚ), q ∈ ProjectiveConicSet C₁ ∩ ProjectiveConicSet C₂ ↔
      q = Projectivization.mk ℚ ![1, 1, 1] (by simp) ∨
      q = Projectivization.mk ℚ ![2, 4, 1] (by simp) ∨
      q = Projectivization.mk ℚ p₁ hp₁ := fun q ↦ by
    have hm := mem_projectiveConicSet_inter_singleTangency_iff (by norm_num) hsym₁ hdet₁ hsym₂
      hp₁ hp₂ hp₃ hon1 hon2 hon3 h12 h13 h23 hon_C₂ htan q
    dsimp only at hm
    rw [hm, hC2eq]
    constructor
    · rintro (⟨x', hx', rfl⟩ | rfl)
      · rw [hpt x']
        rcases (hcoeff x').mp hx' with rfl | rfl
        · left; simp
        · right; left; simp [show (2 : ℚ) ^ 2 = 4 by norm_num]
      · right; right; rfl
    · rintro (rfl | rfl | rfl)
      · left; refine ⟨1, (hcoeff 1).mpr (Or.inl rfl), ?_⟩; rw [hpt 1]; simp
      · left; refine ⟨2, (hcoeff 2).mpr (Or.inr rfl), ?_⟩
        rw [hpt 2]; simp [show (2 : ℚ) ^ 2 = 4 by norm_num]
      · right; rfl
  exact ⟨hsym₁, hdet₁, hsym₂, hdet₂, hon1, hon_C₂, htan,
    by rw [conicCoeffB_of_symm hsym₂]; simp [C₂, conicMatrix_def],
    by simp [C₂, conicCoeffC_def, conicMatrix_def], hinter,
    singleTangency_no_common_selfPolar_triangle (by norm_num) hsym₁ hdet₁ hsym₂ hdet₂
      hp₁ hp₂ hp₃ hon1 hon2 hon3 h12 h13 h23 hon_C₂ htan hdisc⟩

/-- Concrete rational witness of the osculating single-tangency edge case ($a_2' + e_2' = 0$,
$d_2' \ne 0$): the canonical quadratic reduces to a linear equation and recovers $[p_1]$ plus the
unique third-order intersection point $[-2, 4, 1]$. -/
theorem singleTangency_osculating_witness_rat :
    let C₁ : Matrix (Fin 3) (Fin 3) ℚ := canonicalParabolaMatrix
    let C₂ : Matrix (Fin 3) (Fin 3) ℚ := conicMatrix 2 0 0 1 (-2) 2
    let p₁ : Fin 3 → ℚ := ![0, 1, 0]
    C₁.IsSymm ∧ C₁.det ≠ 0 ∧ C₂.IsSymm ∧ C₂.det ≠ 0 ∧
      EuclideanGeometry.IsOnConic C₁ p₁ ∧ EuclideanGeometry.IsOnConic C₂ p₁ ∧
      polarLine C₂ p₁ = (1 : ℚ) • polarLine C₁ p₁ ∧
      conicCoeffA C₂ + conicCoeffE C₂ = 0 ∧ conicCoeffD C₂ ≠ 0 ∧
      (∀ q : ℙ ℚ (Fin 3 → ℚ), q ∈ ProjectiveConicSet C₁ ∩ ProjectiveConicSet C₂ ↔
        q = Projectivization.mk ℚ ![-2, 4, 1] (by simp) ∨
        q = Projectivization.mk ℚ p₁ (by simp [p₁])) ∧
      ¬ ∃ q₀ q₁ q₂ : Fin 3 → ℚ,
        IsSelfPolarTriangle C₁ q₀ q₁ q₂ ∧ IsSelfPolarTriangle C₂ q₀ q₁ q₂ := by
  intro C₁ C₂ p₁
  obtain ⟨hsym₁, hdet₁, hp₁, hp₂, hp₃, hon1, hon2, hon3, h12, h13, h23, hH⟩ :=
    parabola_points_setup
  have hsym₂ : C₂.IsSymm := conicMatrix_isSymm _ _ _ _ _ _
  have hdet₂ : C₂.det ≠ 0 := by dsimp only [C₂]; rw [conicMatrix_def, det_fin_three]; norm_num
  have hon_C₂ : EuclideanGeometry.IsOnConic C₂ p₁ := by
    rw [EuclideanGeometry.isOnConic_iff]
    simp [C₂, p₁, conicMatrix_def, mulVec, dotProduct, Fin.sum_univ_three]
  have htan : polarLine C₂ p₁ = (1 : ℚ) • polarLine C₁ p₁ := by
    ext i; fin_cases i <;>
      simp [C₁, C₂, p₁, polarLine_def, canonicalParabolaMatrix_def, conicMatrix_def, mulVec]
  have hC2eq : (canonicalParabolaFrame C₁ p₁ ![0, 0, 1] ![1, 1, 1])ᵀ * C₂ *
      canonicalParabolaFrame C₁ p₁ ![0, 0, 1] ![1, 1, 1] = C₂ := by
    rw [show canonicalParabolaFrame C₁ p₁ ![0, 0, 1] ![1, 1, 1] = 1 from hH,
      Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  have hae : conicCoeffA ((canonicalParabolaFrame C₁ p₁ ![0, 0, 1] ![1, 1, 1])ᵀ * C₂ *
      canonicalParabolaFrame C₁ p₁ ![0, 0, 1] ![1, 1, 1]) +
      conicCoeffE ((canonicalParabolaFrame C₁ p₁ ![0, 0, 1] ![1, 1, 1])ᵀ * C₂ *
      canonicalParabolaFrame C₁ p₁ ![0, 0, 1] ![1, 1, 1]) = 0 := by
    rw [hC2eq, conicCoeffA_def, conicCoeffE_of_symm hsym₂]
    dsimp only [C₂]; rw [conicMatrix_def]; norm_num
  have hdisc : conicCoeffD ((canonicalParabolaFrame C₁ p₁ ![0, 0, 1] ![1, 1, 1])ᵀ * C₂ *
        canonicalParabolaFrame C₁ p₁ ![0, 0, 1] ![1, 1, 1]) ^ 2 -
      4 * conicCoeffF ((canonicalParabolaFrame C₁ p₁ ![0, 0, 1] ![1, 1, 1])ᵀ * C₂ *
        canonicalParabolaFrame C₁ p₁ ![0, 0, 1] ![1, 1, 1]) *
      (conicCoeffA ((canonicalParabolaFrame C₁ p₁ ![0, 0, 1] ![1, 1, 1])ᵀ * C₂ *
        canonicalParabolaFrame C₁ p₁ ![0, 0, 1] ![1, 1, 1]) +
       conicCoeffE ((canonicalParabolaFrame C₁ p₁ ![0, 0, 1] ![1, 1, 1])ᵀ * C₂ *
        canonicalParabolaFrame C₁ p₁ ![0, 0, 1] ![1, 1, 1])) ≠ 0 := by
    rw [hae, mul_zero, sub_zero, hC2eq, conicCoeffD_of_symm hsym₂]
    dsimp only [C₂]; rw [conicMatrix_def]; norm_num
  have hd_val : conicCoeffD C₂ = 1 := by
    rw [conicCoeffD_of_symm hsym₂]; dsimp only [C₂]; rw [conicMatrix_def]; norm_num
  have hf_val : conicCoeffF C₂ = 2 := by simp [C₂, conicCoeffF_def, conicMatrix_def]
  have hae' : conicCoeffA C₂ + conicCoeffE C₂ = 0 := by rwa [hC2eq] at hae
  have hpt_vec : canonicalIntersectionPoint (canonicalParabolaFrame C₁ p₁ ![0, 0, 1] ![1, 1, 1])
      (-conicCoeffF C₂ / conicCoeffD C₂) = ![-2, 4, 1] := by
    rw [canonicalIntersectionPoint_def,
      show canonicalParabolaFrame C₁ p₁ ![0, 0, 1] ![1, 1, 1] = 1 from hH,
      one_mulVec, hd_val, hf_val]
    ext i; fin_cases i <;> norm_num
  have hpt : Projectivization.mk ℚ (canonicalIntersectionPoint
      (canonicalParabolaFrame C₁ p₁ ![0, 0, 1] ![1, 1, 1]) (-conicCoeffF C₂ / conicCoeffD C₂))
      (canonicalIntersectionPoint_ne_zero
        (canonicalParabolaFrame_det_ne_zero (by norm_num) hsym₁ hdet₁ hp₁ hp₂ hp₃
          hon1 hon2 hon3 h12 h13 h23) (-conicCoeffF C₂ / conicCoeffD C₂)) =
      Projectivization.mk ℚ ![-2, 4, 1] (by simp) :=
    (Projectivization.mk_eq_mk_iff _ _ _ _ _).mpr ⟨1, by simp [hpt_vec]⟩
  have hinter : ∀ q : ℙ ℚ (Fin 3 → ℚ), q ∈ ProjectiveConicSet C₁ ∩ ProjectiveConicSet C₂ ↔
      q = Projectivization.mk ℚ ![-2, 4, 1] (by simp) ∨
      q = Projectivization.mk ℚ p₁ hp₁ := fun q ↦ by
    have hm := mem_projectiveConicSet_inter_osculating_iff (by norm_num) hsym₁ hdet₁ hsym₂
      hp₁ hp₂ hp₃ hon1 hon2 hon3 h12 h13 h23 hon_C₂ htan hae q
    dsimp only at hm
    rw [hm, hC2eq]
    have hd1 : conicCoeffD C₂ ≠ 0 := by rw [hd_val]; norm_num
    constructor
    · rintro (⟨_, rfl⟩ | ⟨hdz, _⟩ | rfl)
      · left; exact hpt
      · exact absurd hdz hd1
      · right; rfl
    · rintro (rfl | rfl)
      · left; exact ⟨hd1, hpt.symm⟩
      · right; right; rfl
  exact ⟨hsym₁, hdet₁, hsym₂, hdet₂, hon1, hon_C₂, htan, hae', by rw [hd_val]; norm_num, hinter,
    singleTangency_no_common_selfPolar_triangle (by norm_num) hsym₁ hdet₁ hsym₂ hdet₂
      hp₁ hp₂ hp₃ hon1 hon2 hon3 h12 h13 h23 hon_C₂ htan hdisc⟩

end Witnesses

end Papers.arxiv_2403_08953
