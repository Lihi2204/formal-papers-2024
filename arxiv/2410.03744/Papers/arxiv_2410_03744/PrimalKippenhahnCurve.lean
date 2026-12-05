module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Blaschke, "Coval description of the
   boundary of a numerical range and the secondary values of a matrix", arXiv:2410.03744 (v1),
   https://arxiv.org/abs/2410.03744. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03744.PrimalKippenhahnVanishing

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Kippenhahn's Convex-Hull Theorem and Concrete Witnesses for `3 × 3` Matrices

Formalization of Kippenhahn's convex-hull theorem $\mathrm{conv}(C(A)) = W(A)$ for $3 \times 3$
matrices with simple spectrum, together with concrete normal and non-normal witnesses. Re-exports
`PrimalKippenhahnVanishing`, `PrimalKippenhahnPoly`, `KippenhahnDualBase`, and
`KippenhahnGeneratingPoly` publicly so callers importing `PrimalKippenhahnCurve` receive the full
primal Kippenhahn curve API.

## Main declarations

- `Papers.arxiv_2410_03744.convexHull_kippenhahnCurve_eq_numericalRange`:
  Kippenhahn's convex-hull theorem $\mathrm{conv}(C(A)) = W(A)$ for simple spectrum.
- `Papers.arxiv_2410_03744.kippenhahnCurve_diag_two_I_neg_one`,
  `Papers.arxiv_2410_03744.exact_oval_of_isStarNormal_fin_three`,
  `Papers.arxiv_2410_03744.exists_nonnormal_fin_three_distinct_noncollinear`:
  concrete non-vacuity witnesses and exact oval description for normal $3 \times 3$ matrices.

All theorems are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_03744

open Complex Matrix Filter
open scoped InnerProductSpace Topology

section PrimalKippenhahnCurveSection

private lemma eq_of_sin_sub_eq_zero {a b : ℝ} (hsin : Real.sin (a - b) = 0)
    (hlo : -Real.pi < a - b) (hhi : a - b < Real.pi) : a = b := by
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
  have hk0 : k = 0 := by
    by_contra hk_ne
    rcases lt_or_gt_of_ne hk_ne with hneg | hpos
    · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
      nlinarith [Real.pi_pos]
    · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hpos
      nlinarith [Real.pi_pos]
  rw [hk0, Int.cast_zero, zero_mul] at hk; linarith

private lemma eval_eval₂_poly_fin2 (D : MvPolynomial (Fin 2) ℝ) (a b : ℝ) (f : Fin 2 → Polynomial ℝ)
    (t : ℝ) (h0 : (f 0).eval t = a) (h1 : (f 1).eval t = b) :
    (MvPolynomial.eval₂ Polynomial.C f D).eval t = MvPolynomial.eval ![a, b] D := by
  simp only [← Polynomial.coe_evalRingHom, MvPolynomial.hom_eval₂]
  have hcomp : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℝ := by ext r; simp
  rw [hcomp]
  exact congrArg (fun g ↦ MvPolynomial.eval₂ (RingHom.id ℝ) g D)
    (by ext i; fin_cases i <;> simp [h0, h1])

private lemma exists_angle_simple_eigenvalues_near {A : Matrix (Fin 3) (Fin 3) ℂ}
    (hnd : A.charpoly.roots.Nodup) (θ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ℝ, |φ - θ| < ε ∧
      ∃ z ∈ kippenhahnSmoothDual A, ∀ w ∈ A.numericalRange,
        w.re * Real.cos φ + w.im * Real.sin φ ≤ z.re * Real.cos φ + z.im * Real.sin φ := by
  let c (i j l : ℕ) : ℝ := (homogeneousKippenhahnPoly A).coeff (mono3 i j l)
  let E3 : MvPolynomial (Fin 2) ℝ := MvPolynomial.C (c 0 0 3)
  let E2 : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.C (c 1 0 2) * MvPolynomial.X 0 + MvPolynomial.C (c 0 1 2) * MvPolynomial.X 1
  let E1 : MvPolynomial (Fin 2) ℝ := MvPolynomial.C (c 2 0 1) * MvPolynomial.X 0 ^ 2 +
    MvPolynomial.C (c 1 1 1) * MvPolynomial.X 0 * MvPolynomial.X 1 +
    MvPolynomial.C (c 0 2 1) * MvPolynomial.X 1 ^ 2
  let E0 : MvPolynomial (Fin 2) ℝ := MvPolynomial.C (c 3 0 0) * MvPolynomial.X 0 ^ 3 +
    MvPolynomial.C (c 2 1 0) * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
    MvPolynomial.C (c 1 2 0) * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 +
    MvPolynomial.C (c 0 3 0) * MvPolynomial.X 1 ^ 3
  let D : MvPolynomial (Fin 2) ℝ := E2 ^ 2 * E1 ^ 2 - 4 * E3 * E1 ^ 3 - 4 * E2 ^ 3 * E0 -
    27 * E3 ^ 2 * E0 ^ 2 + 18 * E3 * E2 * E1 * E0
  have hD_ne : D ≠ 0 := by
    intro hD0
    obtain ⟨a, b, d, hab, had, hbd, hcp⟩ := fin_three_charpoly_splits_distinct hnd
    have hP12 : Polynomial.C (MvPolynomial.aeval ![1, I] E3) * Polynomial.X ^ 3 +
        Polynomial.C (MvPolynomial.aeval ![1, I] E2) * Polynomial.X ^ 2 +
        Polynomial.C (MvPolynomial.aeval ![1, I] E1) * Polynomial.X +
        Polynomial.C (MvPolynomial.aeval ![1, I] E0) =
        Polynomial.C (1 : ℂ) * Polynomial.X ^ 3 + Polynomial.C (a + b + d) * Polynomial.X ^ 2 +
        Polynomial.C (a * b + b * d + d * a) * Polynomial.X + Polynomial.C (a * b * d) := by
      apply Polynomial.funext; intro t
      have h1 : (Polynomial.C (MvPolynomial.aeval ![1, I] E3) * Polynomial.X ^ 3 +
          Polynomial.C (MvPolynomial.aeval ![1, I] E2) * Polynomial.X ^ 2 +
          Polynomial.C (MvPolynomial.aeval ![1, I] E1) * Polynomial.X +
          Polynomial.C (MvPolynomial.aeval ![1, I] E0)).eval t =
          MvPolynomial.aeval ![1, I, t] (homogeneousKippenhahnPoly A) := by
        rw [kippenhahnPoly_fin_three_eq_sum]
        simp only [E3, E2, E1, E0, c, map_add, map_mul, map_pow, mono3_aeval,
          MvPolynomial.aeval_C, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
          Complex.coe_algebraMap]; ring
      rw [h1, aeval_homogeneousKippenhahnPoly_complex]
      have hmat : (1 : ℂ) • realPartMatrix A + I • imagPartMatrix A +
          t • (1 : Matrix (Fin 3) (Fin 3) ℂ) = -(Matrix.scalar (Fin 3) (-t) - A) := by
        ext i j; by_cases hij : i = j
        · subst hij; simp only [realPartMatrix_def, imagPartMatrix_def, Matrix.add_apply,
            Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply_eq,
            Matrix.scalar_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
          field_simp [Complex.I_ne_zero]; ring
        · simp only [realPartMatrix_def, imagPartMatrix_def, Matrix.add_apply, Matrix.sub_apply,
            Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, Matrix.scalar_apply,
            Matrix.diagonal_apply_ne _ hij, smul_eq_mul]
          field_simp [Complex.I_ne_zero]; ring
      rw [hmat, Matrix.det_neg, Fintype.card_fin, ← Matrix.eval_charpoly, hcp]
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X]; ring
    obtain ⟨he3, he2, he1, he0⟩ := cubic_poly_coeffs_eq hP12
    have hDval : MvPolynomial.aeval ![1, I] D = (a - b) ^ 2 * (b - d) ^ 2 * (d - a) ^ 2 := by
      simp only [D, map_add, map_sub, map_mul, map_pow, map_ofNat, he3, he2, he1, he0]; ring
    rw [hD0, map_zero] at hDval
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hab))
      (pow_ne_zero 2 (sub_ne_zero.mpr hbd))) (pow_ne_zero 2 (sub_ne_zero.mpr had.symm)) hDval.symm
  have hD_hom (r u v : ℝ) :
      MvPolynomial.eval ![r * u, r * v] D = r ^ 6 * MvPolynomial.eval ![u, v] D := by
    simp only [D, E3, E2, E1, E0, map_add, map_sub, map_mul, map_pow, map_ofNat,
      MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hP1_ne : MvPolynomial.eval₂ Polynomial.C ![1, Polynomial.X] D ≠ 0 := by
    intro h0; apply hD_ne; apply MvPolynomial.funext; intro q; rw [map_zero]
    rw [show q = ![q 0, q 1] by ext i; fin_cases i <;> rfl]
    let L : Polynomial ℝ := MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, Polynomial.C (q 1)] D
    have hL (x : ℝ) : L.eval x = MvPolynomial.eval ![x, q 1] D :=
      eval_eval₂_poly_fin2 D x (q 1) _ x (by simp) (by simp)
    have hL0 : L = 0 := poly_eq_of_forall_ne_zero fun x hx ↦ by
      rw [hL, Polynomial.eval_zero, show ![x, q 1] = ![x * 1, x * (q 1 / x)] by
        ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hx], hD_hom,
        ← eval_eval₂_poly_fin2 D 1 (q 1 / x) ![1, Polynomial.X] (q 1 / x) (by simp) (by simp),
        h0, Polynomial.eval_zero, mul_zero]
    rw [← hL, hL0, Polynomial.eval_zero]
  have hP2_ne : MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, 1] D ≠ 0 := by
    intro h0; apply hD_ne; apply MvPolynomial.funext; intro q; rw [map_zero]
    rw [show q = ![q 0, q 1] by ext i; fin_cases i <;> rfl]
    let L : Polynomial ℝ := MvPolynomial.eval₂ Polynomial.C ![Polynomial.C (q 0), Polynomial.X] D
    have hL (y : ℝ) : L.eval y = MvPolynomial.eval ![q 0, y] D :=
      eval_eval₂_poly_fin2 D (q 0) y _ y (by simp) (by simp)
    have hL0 : L = 0 := poly_eq_of_forall_ne_zero fun y hy ↦ by
      rw [hL, Polynomial.eval_zero, show ![q 0, y] = ![y * (q 0 / y), y * 1] by
        ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hy], hD_hom,
        ← eval_eval₂_poly_fin2 D (q 0 / y) 1 ![Polynomial.X, 1] (q 0 / y) (by simp) (by simp),
        h0, Polynomial.eval_zero, mul_zero]
    rw [← hL, hL0, Polynomial.eval_zero]
  have hex_phi : ∃ φ : ℝ, |φ - θ| < ε ∧ MvPolynomial.eval ![-Real.cos φ, -Real.sin φ] D ≠ 0 := by
    by_cases hc : Real.cos θ ≠ 0
    · obtain ⟨δ₁, hδ₁, hcos_ne⟩ := Metric.continuousAt_iff.mp
        (Real.continuous_cos.continuousAt (x := θ)) |Real.cos θ| (abs_pos.mpr hc)
      let δ := min ε (min δ₁ (Real.pi / 4))
      have hδ : 0 < δ := lt_min hε (lt_min hδ₁ (by positivity))
      have hcos_I {φ : ℝ} (hφ : φ ∈ Set.Ioo (θ - δ) (θ + δ)) : Real.cos φ ≠ 0 := fun h0 ↦ by
        have hlt := hcos_ne (x := φ) (by
          rw [Real.dist_eq, abs_lt]
          have : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
          constructor <;> linarith [hφ.1, hφ.2])
        simp [Real.dist_eq, h0] at hlt
      have hinj : Set.InjOn (fun φ ↦ Real.sin φ / Real.cos φ) (Set.Ioo (θ - δ) (θ + δ)) := by
        intro φ₁ h₁ φ₂ h₂ heq
        have hle : δ ≤ Real.pi / 4 := (min_le_right _ _).trans (min_le_right _ _)
        refine eq_of_sin_sub_eq_zero ?_ (by linarith [h₁.1, h₂.2, Real.pi_pos])
          (by linarith [h₁.2, h₂.1, Real.pi_pos])
        rw [Real.sin_sub]; linarith [(div_eq_div_iff (hcos_I h₁) (hcos_I h₂)).mp heq]
      let P1 := MvPolynomial.eval₂ Polynomial.C ![1, Polynomial.X] D
      obtain ⟨_, ⟨φ, hφI, rfl⟩, ht_not⟩ :=
        (((Set.Ioo_infinite (by linarith : θ - δ < θ + δ)).image hinj).sdiff
          P1.roots.toFinset.finite_toSet).nonempty
      refine ⟨φ, by rw [abs_lt]; have : δ ≤ ε := min_le_left _ _; constructor <;>
        linarith [hφI.1, hφI.2], ?_⟩
      have h1 := hD_hom (-Real.cos φ) 1 (Real.sin φ / Real.cos φ)
      rw [show ![-Real.cos φ * 1, -Real.cos φ * (Real.sin φ / Real.cos φ)] =
        ![-Real.cos φ, -Real.sin φ] by ext i; fin_cases i <;> simp [mul_div_cancel₀ _ (hcos_I hφI)]]
        at h1
      rw [h1, ← eval_eval₂_poly_fin2 D 1 (Real.sin φ / Real.cos φ) ![1, Polynomial.X]
        (Real.sin φ / Real.cos φ) (by simp) (by simp)]
      exact mul_ne_zero (pow_ne_zero 6 (neg_ne_zero.mpr (hcos_I hφI))) fun h0 ↦
        ht_not (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP1_ne).mpr h0))
    · push Not at hc
      have hs : Real.sin θ ≠ 0 := fun h0 ↦ by
        have htrig := Real.cos_sq_add_sin_sq θ; rw [hc, h0] at htrig; norm_num at htrig
      obtain ⟨δ₁, hδ₁, hsin_ne⟩ := Metric.continuousAt_iff.mp
        (Real.continuous_sin.continuousAt (x := θ)) |Real.sin θ| (abs_pos.mpr hs)
      let δ := min ε (min δ₁ (Real.pi / 4))
      have hδ : 0 < δ := lt_min hε (lt_min hδ₁ (by positivity))
      have hsin_I {φ : ℝ} (hφ : φ ∈ Set.Ioo (θ - δ) (θ + δ)) : Real.sin φ ≠ 0 := fun h0 ↦ by
        have hlt := hsin_ne (x := φ) (by
          rw [Real.dist_eq, abs_lt]
          have : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
          constructor <;> linarith [hφ.1, hφ.2])
        simp [Real.dist_eq, h0] at hlt
      have hinj : Set.InjOn (fun φ ↦ Real.cos φ / Real.sin φ) (Set.Ioo (θ - δ) (θ + δ)) := by
        intro φ₁ h₁ φ₂ h₂ heq
        have hle : δ ≤ Real.pi / 4 := (min_le_right _ _).trans (min_le_right _ _)
        refine (eq_of_sin_sub_eq_zero ?_ (by linarith [h₁.2, h₂.1, Real.pi_pos])
          (by linarith [h₁.1, h₂.2, Real.pi_pos])).symm
        rw [Real.sin_sub]; linarith [(div_eq_div_iff (hsin_I h₁) (hsin_I h₂)).mp heq]
      let P2 := MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, 1] D
      obtain ⟨_, ⟨φ, hφI, rfl⟩, ht_not⟩ :=
        (((Set.Ioo_infinite (by linarith : θ - δ < θ + δ)).image hinj).sdiff
          P2.roots.toFinset.finite_toSet).nonempty
      refine ⟨φ, by rw [abs_lt]; have : δ ≤ ε := min_le_left _ _; constructor <;>
        linarith [hφI.1, hφI.2], ?_⟩
      have h1 := hD_hom (-Real.sin φ) (Real.cos φ / Real.sin φ) 1
      rw [show ![-Real.sin φ * (Real.cos φ / Real.sin φ), -Real.sin φ * 1] =
        ![-Real.cos φ, -Real.sin φ] by ext i; fin_cases i <;> simp [mul_div_cancel₀ _ (hsin_I hφI)]]
        at h1
      rw [h1, ← eval_eval₂_poly_fin2 D (Real.cos φ / Real.sin φ) 1 ![Polynomial.X, 1]
        (Real.cos φ / Real.sin φ) (by simp) (by simp)]
      exact mul_ne_zero (pow_ne_zero 6 (neg_ne_zero.mpr (hsin_I hφI))) fun h0 ↦
        ht_not (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP2_ne).mpr h0))
  obtain ⟨φ, hφ_near, hDφ⟩ := hex_phi
  let μ : Fin 3 → ℝ :=
    (isHermitian_realPartMatrix (Complex.exp (-(Complex.I * (φ : ℂ))) • A)).eigenvalues
  have hprod_eval (w : ℝ) : homogeneousKippenhahnPolyEval A (-Real.cos φ) (-Real.sin φ) w =
      (w - μ 0) * (w - μ 1) * (w - μ 2) := by
    rw [homogeneousKippenhahnPolyEval_neg_cos_neg_sin_eq_prod_eigenvalues, Fin.prod_univ_three]
  have hμ_inj : Function.Injective μ := by
    have hPeq : Polynomial.C (MvPolynomial.eval ![-Real.cos φ, -Real.sin φ] E3) * Polynomial.X ^ 3 +
        Polynomial.C (MvPolynomial.eval ![-Real.cos φ, -Real.sin φ] E2) * Polynomial.X ^ 2 +
        Polynomial.C (MvPolynomial.eval ![-Real.cos φ, -Real.sin φ] E1) * Polynomial.X +
        Polynomial.C (MvPolynomial.eval ![-Real.cos φ, -Real.sin φ] E0) =
        Polynomial.C (1 : ℝ) * Polynomial.X ^ 3 + Polynomial.C (-(μ 0 + μ 1 +
          μ 2)) * Polynomial.X ^ 2 +
        Polynomial.C (μ 0 * μ 1 + μ 1 * μ 2 + μ 2 * μ 0) * Polynomial.X +
        Polynomial.C (-(μ 0 * μ 1 * μ 2)) := by
      apply Polynomial.funext; intro w
      have h1 : (Polynomial.C (MvPolynomial.eval ![-Real.cos φ, -Real.sin φ] E3) *
          Polynomial.X ^ 3 +
          Polynomial.C (MvPolynomial.eval ![-Real.cos φ, -Real.sin φ] E2) * Polynomial.X ^ 2 +
          Polynomial.C (MvPolynomial.eval ![-Real.cos φ, -Real.sin φ] E1) * Polynomial.X +
          Polynomial.C (MvPolynomial.eval ![-Real.cos φ, -Real.sin φ] E0)).eval w =
          homogeneousKippenhahnPolyEval A (-Real.cos φ) (-Real.sin φ) w := by
        rw [← eval_homogeneousKippenhahnPoly, kippenhahnPoly_fin_three_eq_sum]
        simp only [E3, E2, E1, E0, c, map_add, map_mul, map_pow, mono3_eval,
          MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]; ring
      rw [h1, hprod_eval]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
        Polynomial.eval_X]; ring
    obtain ⟨he3, he2, he1, he0⟩ := cubic_poly_coeffs_eq hPeq
    have hdisc : MvPolynomial.eval ![-Real.cos φ, -Real.sin φ] D =
        (μ 0 - μ 1) ^ 2 * (μ 1 - μ 2) ^ 2 * (μ 2 - μ 0) ^ 2 := by
      simp only [D, map_add, map_sub, map_mul, map_pow, map_ofNat, he3, he2, he1, he0]; ring
    rw [hdisc] at hDφ
    have h01 : μ 0 ≠ μ 1 := fun h ↦ hDφ (by rw [h]; ring)
    have h12 : μ 1 ≠ μ 2 := fun h ↦ hDφ (by rw [h]; ring)
    have h20 : μ 2 ≠ μ 0 := fun h ↦ hDφ (by rw [h]; ring)
    intro i j hij
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 => rfl
    | 0, 1 => exact absurd hij h01
    | 1, 0 => exact absurd hij.symm h01
    | 1, 2 => exact absurd hij h12
    | 2, 1 => exact absurd hij.symm h12
    | 2, 0 => exact absurd hij h20
    | 0, 2 => exact absurd hij.symm h20
  obtain ⟨k, hkmax⟩ := Finite.exists_max μ
  let u : ℝ := -Real.cos φ
  let v : ℝ := -Real.sin φ
  let w : ℝ := μ k
  have hF0 : homogeneousKippenhahnPolyEval A u v w = 0 := by
    rw [hprod_eval]; fin_cases k <;> simp [w]
  have hdw : MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 2 (homogeneousKippenhahnPoly A)) ≠
      0 := by
    have hderiv : HasDerivAt (fun t : ℝ ↦ homogeneousKippenhahnPolyEval A u v t)
        ((w - μ 1) * (w - μ 2) + (w - μ 0) * (w - μ 2) + (w - μ 0) * (w - μ 1)) w := by
      have h0 := (hasDerivAt_id' w).sub_const (μ 0)
      have h1 := (hasDerivAt_id' w).sub_const (μ 1)
      have h2 := (hasDerivAt_id' w).sub_const (μ 2)
      exact (((h0.mul h1).mul h2).congr_of_eventuallyEq (Eventually.of_forall fun t ↦
        hprod_eval t)).congr_deriv (by dsimp only [Pi.mul_apply]; ring)
    rw [(hasDerivAt_homogeneousKippenhahnPolyEval_w A u v w).unique hderiv]
    dsimp only [w]
    match k with
    | 0 =>
      have h0 : (μ 0 - μ 1) * (μ 0 - μ 2) + (μ 0 - μ 0) * (μ 0 - μ 2) +
          (μ 0 - μ 0) * (μ 0 - μ 1) = (μ 0 - μ 1) * (μ 0 - μ 2) := by ring
      rw [h0]; exact mul_ne_zero (sub_ne_zero.mpr (hμ_inj.ne (by decide)))
        (sub_ne_zero.mpr (hμ_inj.ne (by decide)))
    | 1 =>
      have h1 : (μ 1 - μ 1) * (μ 1 - μ 2) + (μ 1 - μ 0) * (μ 1 - μ 2) +
          (μ 1 - μ 0) * (μ 1 - μ 1) = (μ 1 - μ 0) * (μ 1 - μ 2) := by ring
      rw [h1]; exact mul_ne_zero (sub_ne_zero.mpr (hμ_inj.ne (by decide)))
        (sub_ne_zero.mpr (hμ_inj.ne (by decide)))
    | 2 =>
      have h2 : (μ 2 - μ 1) * (μ 2 - μ 2) + (μ 2 - μ 0) * (μ 2 - μ 2) +
          (μ 2 - μ 0) * (μ 2 - μ 1) = (μ 2 - μ 0) * (μ 2 - μ 1) := by ring
      rw [h2]; exact mul_ne_zero (sub_ne_zero.mpr (hμ_inj.ne (by decide)))
        (sub_ne_zero.mpr (hμ_inj.ne (by decide)))
  let z : ℂ :=
    ⟨MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 0 (homogeneousKippenhahnPoly A)) /
       MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 2 (homogeneousKippenhahnPoly A)),
     MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 1 (homogeneousKippenhahnPoly A)) /
       MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 2 (homogeneousKippenhahnPoly A))⟩
  have hz_re : z.re * MvPolynomial.eval ![u, v,
    w] (MvPolynomial.pderiv 2 (homogeneousKippenhahnPoly A)) =
      MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 0 (homogeneousKippenhahnPoly A)) :=
    div_mul_cancel₀ _ hdw
  have hz_im : z.im * MvPolynomial.eval ![u, v,
    w] (MvPolynomial.pderiv 2 (homogeneousKippenhahnPoly A)) =
      MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 1 (homogeneousKippenhahnPoly A)) :=
    div_mul_cancel₀ _ hdw
  have hz_mem : z ∈ kippenhahnSmoothDual A :=
    mem_kippenhahnSmoothDual_iff.mpr ⟨u, v, w, hF0, hdw, hz_re, hz_im⟩
  have hz_supp : z.re * Real.cos φ + z.im * Real.sin φ = μ k := by
    have heul := euler_homogeneousKippenhahnPoly A u v w
    rw [hF0, mul_zero] at heul
    have hmul : (u * z.re + v * z.im + w) *
        MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 2 (homogeneousKippenhahnPoly A)) = 0 := by
      linear_combination heul + u * hz_re + v * hz_im
    have hlin := (mul_eq_zero.mp hmul).resolve_right hdw
    simp only [u, v, w] at hlin; linarith
  refine ⟨φ, hφ_near, z, hz_mem, fun y hy ↦ ?_⟩
  rw [hz_supp]
  exact (re_mul_cos_add_im_mul_sin_le_iSup_eigenvalues A φ hy).trans (ciSup_le hkmax)

/-- **Kippenhahn's convex-hull theorem for $3 \times 3$ matrices with simple spectrum**:
$\mathrm{conv}(C(A)) = W(A)$. -/
theorem convexHull_kippenhahnCurve_eq_numericalRange {A : Matrix (Fin 3) (Fin 3) ℂ}
    (hnd : A.charpoly.roots.Nodup) :
    convexHull ℝ (kippenhahnCurve A) = A.numericalRange := by
  refine Set.Subset.antisymm
    (convexHull_min (kippenhahnCurve_subset_numericalRange A) (Matrix.convex_numericalRange A)) ?_
  intro z₀ hz₀; by_contra hz₀_not
  let K : Set ℂ := convexHull ℝ (kippenhahnCurve A)
  obtain ⟨f, c, hfc_lt, hc_lt⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (kippenhahnCurve A)) (isCompact_kippenhahnCurve A).convexHull.isClosed
    hz₀_not
  obtain ⟨_, _, z₁, hz₁, _⟩ := exists_angle_simple_eigenvalues_near hnd 0 zero_lt_one
  have hz₁K : z₁ ∈ K := subset_convexHull ℝ _ (kippenhahnCurve_def A ▸ subset_closure hz₁)
  have hflin (w : ℂ) : f w = f 1 * w.re + f I * w.im := by
    have hw : w = w.re • (1 : ℂ) + w.im • I := by apply Complex.ext <;> simp [Complex.real_smul]
    conv_lhs => rw [hw]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  let u : ℂ := ⟨f 1, f I⟩
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have hf1 : f 1 = 0 := congrArg Complex.re h0
    have hfI : f I = 0 := congrArg Complex.im h0
    linarith [hfc_lt z₁ hz₁K, show f z₁ = 0 by rw [hflin, hf1, hfI]; ring,
      show f z₀ = 0 by rw [hflin, hf1, hfI]; ring]
  have hr_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  let θ : ℝ := Complex.arg u
  have hproj (w : ℂ) : w.re * Real.cos θ + w.im * Real.sin θ = f w / ‖u‖ := by
    have hcos : Real.cos θ = f 1 / ‖u‖ := by simpa [θ, u] using Complex.cos_arg hu_ne
    have hsin : Real.sin θ = f I / ‖u‖ := by simpa [θ, u] using Complex.sin_arg u
    rw [hcos, hsin, hflin w]; field_simp [hr_pos.ne']
  let c' : ℝ := c / ‖u‖
  have hgap : 0 < z₀.re * Real.cos θ + z₀.im * Real.sin θ - c' := by
    rw [hproj]; dsimp only [c']; rw [← sub_div]; exact div_pos (sub_pos.mpr hc_lt) hr_pos
  let M : ℝ := A.numericalRadius
  have hM0 : 0 ≤ M := Matrix.numericalRadius_nonneg A
  have hcont : Continuous fun φ : ℝ ↦
      (M + ‖z₀‖) * (|Real.cos φ - Real.cos θ| + |Real.sin φ - Real.sin θ|) :=
    continuous_const.mul (((Real.continuous_cos.sub continuous_const).abs).add
      ((Real.continuous_sin.sub continuous_const).abs))
  obtain ⟨ε, hε_pos, hε⟩ := Metric.continuousAt_iff.mp hcont.continuousAt _ hgap
  obtain ⟨φ, hφ_near, zφ, hzφ_sm, hzφ_max⟩ := exists_angle_simple_eigenvalues_near hnd θ hε_pos
  have hzφ_lt : zφ.re * Real.cos θ + zφ.im * Real.sin θ < c' := by
    rw [hproj]; dsimp only [c']
    exact div_lt_div_of_pos_right
      (hfc_lt zφ (subset_convexHull ℝ _ (kippenhahnCurve_def A ▸ subset_closure hzφ_sm))) hr_pos
  have hzφ_ge : z₀.re * Real.cos φ + z₀.im * Real.sin φ ≤
      zφ.re * Real.cos φ + zφ.im * Real.sin φ := hzφ_max z₀ hz₀
  have hbound : (M + ‖z₀‖) * (|Real.cos φ - Real.cos θ| + |Real.sin φ - Real.sin θ|) <
      z₀.re * Real.cos θ + z₀.im * Real.sin θ - c' := by
    have hd := hε (by simpa [Real.dist_eq] using hφ_near)
    rw [Real.dist_eq, show (M + ‖z₀‖) * (|Real.cos θ - Real.cos θ| +
      |Real.sin θ - Real.sin θ|) = 0 by simp, sub_zero,
      abs_of_nonneg (mul_nonneg (add_nonneg hM0 (norm_nonneg z₀)) (by positivity))] at hd
    exact hd
  have hdiff (w : ℂ) (a b : ℝ) : (w.re * Real.cos a + w.im * Real.sin a) -
      (w.re * Real.cos b + w.im * Real.sin b) ≤
      ‖w‖ * (|Real.cos a - Real.cos b| + |Real.sin a - Real.sin b|) := by
    have h1 : w.re * (Real.cos a - Real.cos b) ≤ ‖w‖ * |Real.cos a - Real.cos b| :=
      (le_abs_self _).trans ((abs_mul _ _).le.trans
        (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm w) (abs_nonneg _)))
    have h2 : w.im * (Real.sin a - Real.sin b) ≤ ‖w‖ * |Real.sin a - Real.sin b| :=
      (le_abs_self _).trans ((abs_mul _ _).le.trans
        (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm w) (abs_nonneg _)))
    linarith
  have hzφ_norm : ‖zφ‖ ≤ M := Matrix.norm_le_numericalRadius_of_mem
    (kippenhahnSmoothDual_subset_numericalRange A hzφ_sm)
  have hdz0 := hdiff z₀ θ φ
  rw [abs_sub_comm (Real.cos θ), abs_sub_comm (Real.sin θ)] at hdz0
  have hdzφ := (hdiff zφ φ θ).trans
    (mul_le_mul_of_nonneg_right hzφ_norm (add_nonneg (abs_nonneg _) (abs_nonneg _)))
  linarith

/-! ### Concrete Witnesses and Exact Oval for Normal `3 × 3` Matrices -/

/-- Concrete diagonal witness `D = diag(2, i, -1)`: Kippenhahn curve, membership/non-membership,
vanishing of `primalKippenhahnPoly`, and non-collinearity of eigenvalues. -/
theorem kippenhahnCurve_diag_two_I_neg_one :
    let D : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![(2 : ℂ), Complex.I, -1]
    kippenhahnCurve D = {2, Complex.I, -1} ∧
      (2 : ℂ) ∈ kippenhahnCurve D ∧
      (1 / 2 : ℂ) ∉ kippenhahnCurve D ∧
      MvPolynomial.eval ![2, 0] (primalKippenhahnPoly D) = 0 ∧
      ¬ Collinear ℝ ({(2 : ℂ), Complex.I, -1} : Set ℂ) := by
  intro D
  have hinj : Function.Injective ![(2 : ℂ), Complex.I, -1] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; norm_num [Complex.ext_iff] at hij)
  have hrange : Set.range ![(2 : ℂ), Complex.I, -1] = {2, Complex.I, -1} := by
    ext z; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have hcurve : kippenhahnCurve D = {2, Complex.I, -1} :=
    (kippenhahnCurve_diagonal_of_injective hinj).trans hrange
  have h2mem : (2 : ℂ) ∈ kippenhahnCurve D := by rw [hcurve]; simp
  refine ⟨hcurve, h2mem, ?_, ?_, ?_⟩
  · rw [hcurve]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Complex.ext_iff]; norm_num
  · simpa using eval_primalKippenhahnPoly_eq_zero_of_mem_kippenhahnCurve D h2mem
  · rw [collinear_complex_iff_tripleAreaDet_eq_zero, tripleAreaDet_def]; norm_num

/-- For a normal $3 \times 3$ matrix with three distinct eigenvalues $a, b, c$, the squared
product of pole distances $r(a)^2 r(b)^2 r(c)^2 = 0$ cuts out $C(A)$ exactly. -/
theorem exact_oval_of_isStarNormal_fin_three (A : Matrix (Fin 3) (Fin 3) ℂ) [IsStarNormal A]
    {a b c : ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hroots : A.charpoly.roots = {a, b, c}) :
    let f : MvPolynomial (Fin 3) ℝ :=
      MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 2
    f ≠ 0 ∧ ∀ z : ℂ, MvPolynomial.eval (fun j ↦ ovalDist z (![a, b, c] j)) f = 0 ↔
      z ∈ kippenhahnCurve A := by
  intro f
  have hinj : Function.Injective ![a, b, c] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hmap : Finset.univ.val.map ![a, b, c] = {a, b, c} := by
    change Multiset.map ![a, b, c] {0, 1, 2} = {a, b, c}; simp
  have hcurve : kippenhahnCurve A = Set.range ![a, b, c] :=
    kippenhahnCurve_eq_range_of_isStarNormal A hinj (hroots.trans hmap.symm)
  refine ⟨fun h0 ↦ by have h1 := congrArg (MvPolynomial.eval ![1, 1, 1]) h0; simp [f] at h1,
    fun z ↦ ?_⟩
  rw [hcurve]
  simp only [f, map_mul, map_pow, MvPolynomial.eval_X, ovalDist_def, mul_eq_zero, sq_eq_zero_iff,
    norm_eq_zero, sub_eq_zero, Set.mem_range, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  constructor
  · rintro ((rfl | rfl) | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp

/-- Non-vacuity witness: there exists a non-normal $3 \times 3$ matrix with three distinct
non-collinear eigenvalues `{2, I, -1}`. -/
theorem exists_nonnormal_fin_three_distinct_noncollinear :
    ∃ A : Matrix (Fin 3) (Fin 3) ℂ, ¬ IsStarNormal A ∧
      A.charpoly.roots = {2, Complex.I, -1} ∧
      ¬ Collinear ℝ ({(2 : ℂ), Complex.I, -1} : Set ℂ) := by
  let A : Matrix (Fin 3) (Fin 3) ℂ := !![(2 : ℂ), 1, 0; 0, Complex.I, 1; 0, 0, -1]
  refine ⟨A, ?_, ?_, kippenhahnCurve_diag_two_I_neg_one.2.2.2.2⟩
  · intro hnorm
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 0)
      (by simpa [star_eq_conjTranspose] using hnorm.star_comm_self.eq : Aᴴ * A = A * Aᴴ)
    simp only [A, Matrix.mul_apply, Fin.sum_univ_three, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h00
    norm_num at h00
  · have hcp : A.charpoly = (Polynomial.X - Polynomial.C 2) *
        (Polynomial.X - Polynomial.C Complex.I) * (Polynomial.X - Polynomial.C (-1)) := by
      rw [Matrix.charpoly, Matrix.det_fin_three]
      simp [A, Matrix.charmatrix]
    rw [hcp, show (Polynomial.X - Polynomial.C (2 : ℂ)) * (Polynomial.X - Polynomial.C Complex.I) *
        (Polynomial.X - Polynomial.C (-1 : ℂ)) =
        (Multiset.map (fun a : ℂ ↦ Polynomial.X - Polynomial.C a) {2, Complex.I, -1}).prod by
        simp [mul_assoc], Polynomial.roots_multiset_prod_X_sub_C]

end PrimalKippenhahnCurveSection

end Papers.arxiv_2410_03744
