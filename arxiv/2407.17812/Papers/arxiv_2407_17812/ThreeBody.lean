module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Moeckel, "Partially rigid motions
   in the n-body problem", arXiv:2407.17812 (v1), https://arxiv.org/abs/2407.17812. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2407_17812.ReducedODE

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The Three-Body Problem is Unhinged

Section 3 formalization of Moeckel's unhinged theorem for the Newtonian three-body problem in
$\mathbb{R}^d$ (and any real inner-product space $E$): the $2 \times 2$ linear system
`\label{eq_le3bp}` for $(\rho_{12}, g_{23})$, determinant elimination via `threeBodyDetPoly`,
non-existence of positive-mass hinged three-body solutions, the upper bound $\rho(3, d) \le 2$,
and Section-1 sharpness / non-vacuity witnesses.

## Main declarations

- `threeBodyLinRHS12`, `threeBodyLinRHS13`, `coordGDdotRHS_threeBody_zero_one`,
  `coordGDdotRHS_threeBody_zero_two`: linear equations `\label{eq_le3bp}` and bridge to
  `coordGDdotRHS`.
- `threeBodyDetPoly`, `threeBodyDetPoly_ne_zero`, `eval_threeBodyDetPoly_eq_zero_of_linRHS`:
  cleared determinant polynomial $p(x) = 8x^6 - 5(r_{12}^3 + r_{13}^3)x^3 + 3(r_{12}^2 - r_{13}^2)
  (r_{13}^3 - r_{12}^3)x + 2 r_{12}^3 r_{13}^3$ (whose multiple $x^2 p(x)$ has degree $8$ and
  leading coefficient $8$), nonvanishing coefficient in degree $6$, and determinant elimination.
- `hasConstantDistanceOn_of_two_const_threeBody`,
  `isRelativeEquilibriumDistOn_of_two_const_threeBody`, `not_isHingedSolutionOn_threeBody`: the
  three-body unhinged theorem across all ambient dimensions.
- `fixesKDistancesForceRelEq_three_two`, `celestialRigidityNumber_three_le_two`: $\rho(3, d) \le 2$.
- `exists_hingedSolutionOn_zero_mass_threeBody`, `exists_positive_mass_relEq_threeBody`:
  zero-mass circular-orbit hinged counterexample (`Unhinged8.tex:248`) and positive-mass
  equilateral relative equilibrium witness.

## Source correspondence

From `Unhinged8.tex` (`arXiv:2407.17812v1`):
- `\label{eq_le3bp}` (`Unhinged8.tex:405-425`): `threeBodyLinRHS12`, `threeBodyLinRHS13`,
  `coordGDdotRHS_threeBody_zero_one`, `coordGDdotRHS_threeBody_zero_two`.
- Determinant elimination (`Unhinged8.tex:426-428`): `Unhinged8.tex:426-427` ends `"The
  determinant is"` with no printed displayed formula before citing $p = 0$ on line 428;
  `threeBodyDetPoly` reconstructs the exact cleared polynomial directly from `\label{eq_le3bp}`.
- Unhinged theorem (`Unhinged8.tex:245-247, 428-429`) & zero-mass remark (`Unhinged8.tex:248`):
  `not_isHingedSolutionOn_threeBody`, `celestialRigidityNumber_three_le_two`,
  `exists_hingedSolutionOn_zero_mass_threeBody`.

## Formalization Notes

None. (`Unhinged8.tex:426-427` omits the displayed formula after `"The determinant is"` before
referring to $p = 0$ at `Unhinged8.tex:428`; no false formula is stated, and the polynomial is
reconstructed directly from `\label{eq_le3bp}` in `threeBodyDetPoly`.)
-/

public section

namespace Papers.arxiv_2407_17812

open Dynamics Polynomial
open scoped InnerProductSpace Matrix

/-! ### 1. Three-body reduced linear system -/

section ThreeBodyLinearSystem

/-- Right-hand side of the first linear equation in `\label{eq_le3bp}` (`Unhinged8.tex:422`) for
$\ddot{g}_{12}$ when $g_{12} = g_{13} = 0$, evaluated at $m_3, r_{12}, r_{13}, x = r_{23},
\rho_{12}, g_{23}$. -/
noncomputable def threeBodyLinRHS12 (m3 r12 r13 x rho12 g23 : ℝ) : ℝ :=
  (2 * m3 * (r13⁻¹ ^ 3 - x⁻¹ ^ 3)) * rho12 +
    (m3 / 2) * (4 * r13⁻¹ ^ 3 + 3 * (r12 ^ 2 - r13 ^ 2) * x⁻¹ ^ 5 - x⁻¹ ^ 3) * g23

lemma threeBodyLinRHS12_def (m3 r12 r13 x rho12 g23 : ℝ) :
    threeBodyLinRHS12 m3 r12 r13 x rho12 g23 =
      (2 * m3 * (r13⁻¹ ^ 3 - x⁻¹ ^ 3)) * rho12 +
        (m3 / 2) * (4 * r13⁻¹ ^ 3 + 3 * (r12 ^ 2 - r13 ^ 2) * x⁻¹ ^ 5 - x⁻¹ ^ 3) * g23 := by
  rfl

/-- Right-hand side of the second linear equation in `\label{eq_le3bp}` (`Unhinged8.tex:423`) for
$\ddot{g}_{13}$ when $g_{12} = g_{13} = 0$, evaluated at $m_2, r_{12}, r_{13}, x = r_{23},
\rho_{12}, g_{23}$. -/
noncomputable def threeBodyLinRHS13 (m2 r12 r13 x rho12 g23 : ℝ) : ℝ :=
  (2 * m2 * (x⁻¹ ^ 3 - r12⁻¹ ^ 3)) * rho12 +
    (m2 / 2) * (4 * r12⁻¹ ^ 3 + 3 * (r13 ^ 2 - r12 ^ 2) * x⁻¹ ^ 5 - x⁻¹ ^ 3) * g23

lemma threeBodyLinRHS13_def (m2 r12 r13 x rho12 g23 : ℝ) :
    threeBodyLinRHS13 m2 r12 r13 x rho12 g23 =
      (2 * m2 * (x⁻¹ ^ 3 - r12⁻¹ ^ 3)) * rho12 +
        (m2 / 2) * (4 * r12⁻¹ ^ 3 + 3 * (r13 ^ 2 - r12 ^ 2) * x⁻¹ ^ 5 - x⁻¹ ^ 3) * g23 := by
  rfl

private lemma coordRho_self_zero {n : ℕ} [NeZero n] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (q v : Fin n → E) (i : Fin n) : coordRho q v i i = 0 := by
  linarith [coordRho_antisymm q v i i]

private lemma coordRho_last3_right {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q v : Fin 3 → E) (a : Fin 3) : coordRho q v a 2 = 0 := by
  have hlast : (lastIdx 3 : Fin 3) = 2 := by rw [lastIdx_def]; rfl
  rw [← hlast, ← skewRep_gramR_apply, skewRep_last_right (gramR_isSkew q v)]

private lemma coordRho_last3_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q v : Fin 3 → E) (a : Fin 3) : coordRho q v 2 a = 0 := by
  have hlast : (lastIdx 3 : Fin 3) = 2 := by rw [lastIdx_def]; rfl
  rw [← hlast, ← skewRep_gramR_apply, skewRep_last_left (gramR_isSkew q v)]

/-- Exact algebraic bridge from `coordGDdotRHS m q v 0 1` to `threeBodyLinRHS12` when $q$ is
collision-free and $g_{01} = g_{02} = 0$ (`\label{eq_le3bp}`, first equation). -/
theorem coordGDdotRHS_threeBody_zero_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (m : Fin 3 → ℝ) (q v : Fin 3 → E)
    (hq : IsCollisionFree q) (hg01 : coordG q v 0 1 = 0) (hg02 : coordG q v 0 2 = 0) :
    coordGDdotRHS m q v 0 1 =
      threeBodyLinRHS12 (m 2) ‖q 0 - q 1‖ ‖q 0 - q 2‖ ‖q 1 - q 2‖
        (coordRho q v 0 1) (coordG q v 1 2) := by
  have hr01 := hq.norm_sub_ne_zero (by decide : (0 : Fin 3) ≠ 1)
  have hr02 := hq.norm_sub_ne_zero (by decide : (0 : Fin 3) ≠ 2)
  have hr12 := hq.norm_sub_ne_zero (by decide : (1 : Fin 3) ≠ 2)
  have hg_self : ∀ a : Fin 3, coordG q v a a = 0 := fun a ↦ by simp [coordG_eq_inner]
  have hg10 := (coordG_comm q v 1 0).trans hg01; have hg20 := (coordG_comm q v 2 0).trans hg02
  have her0 : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
  have her1 : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
  rw [coordGDdotRHS_def, eVec_dotProduct_mulVec_eVec, eVec_dotProduct_mulVec_eVec,
    eVec_dotProduct_mulVec_eVec]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_three, symmRep_gramG_apply, skewRep_gramR_apply, symmRep_gramB_apply,
    albouyChencinerA_def, wintnerConleyMatrix_def, albouyChencinerADot_def, Matrix.neg_apply,
    Matrix.of_apply, threeBodyLinRHS12_def, Fin.isValue]
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, her0, her1, Finset.sum_insert,
    Finset.mem_singleton, not_false_eq_true, Finset.sum_singleton, sub_self, norm_zero, hg_self,
    hg01, hg02, hg10, hg20, coordG_comm q v 2 1, coordRho_self_zero q v, coordRho_last3_right,
    coordRho_last3_left, coordRho_antisymm q v 1 0, norm_sub_rev (q 1) (q 0),
    norm_sub_rev (q 2) (q 0), norm_sub_rev (q 2) (q 1), div_eq_mul_inv, inv_pow, mul_zero,
    zero_mul, add_zero, zero_add, zero_sub, neg_zero]
  field_simp [hr01, hr02, hr12]; ring

/-- Exact algebraic bridge from `coordGDdotRHS m q v 0 2` to `threeBodyLinRHS13` when $q$ is
collision-free and $g_{01} = g_{02} = 0$ (`\label{eq_le3bp}`, second equation). -/
theorem coordGDdotRHS_threeBody_zero_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (m : Fin 3 → ℝ) (q v : Fin 3 → E)
    (hq : IsCollisionFree q) (hg01 : coordG q v 0 1 = 0) (hg02 : coordG q v 0 2 = 0) :
    coordGDdotRHS m q v 0 2 =
      threeBodyLinRHS13 (m 1) ‖q 0 - q 1‖ ‖q 0 - q 2‖ ‖q 1 - q 2‖
        (coordRho q v 0 1) (coordG q v 1 2) := by
  have hr01 := hq.norm_sub_ne_zero (by decide : (0 : Fin 3) ≠ 1)
  have hr02 := hq.norm_sub_ne_zero (by decide : (0 : Fin 3) ≠ 2)
  have hr12 := hq.norm_sub_ne_zero (by decide : (1 : Fin 3) ≠ 2)
  have hg_self : ∀ a : Fin 3, coordG q v a a = 0 := fun a ↦ by simp [coordG_eq_inner]
  have hg10 := (coordG_comm q v 1 0).trans hg01; have hg20 := (coordG_comm q v 2 0).trans hg02
  have her0 : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
  have her2 : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
  rw [coordGDdotRHS_def, eVec_dotProduct_mulVec_eVec, eVec_dotProduct_mulVec_eVec,
    eVec_dotProduct_mulVec_eVec]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_three, symmRep_gramG_apply, skewRep_gramR_apply, symmRep_gramB_apply,
    albouyChencinerA_def, wintnerConleyMatrix_def, albouyChencinerADot_def, Matrix.neg_apply,
    Matrix.of_apply, threeBodyLinRHS13_def, Fin.isValue]
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, her0, her2, Finset.sum_insert,
    Finset.mem_singleton, not_false_eq_true, Finset.sum_singleton, sub_self, norm_zero, hg_self,
    hg01, hg02, hg10, hg20, coordG_comm q v 2 1, coordRho_self_zero q v, coordRho_last3_right,
    coordRho_last3_left, coordRho_antisymm q v 1 0, norm_sub_rev (q 1) (q 0),
    norm_sub_rev (q 2) (q 0), norm_sub_rev (q 2) (q 1), div_eq_mul_inv, inv_pow, mul_zero,
    zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero]
  field_simp [hr01, hr02, hr12]; ring

/-- Along any Newtonian three-body solution on an open set $I$ with constant mutual distances
$r_{01}$ and $r_{02}$, both linear equations in `\label{eq_le3bp}` vanish at every $t \in I$. -/
theorem threeBodyLinRHS_eq_zero_of_hasConstantDistanceOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : Fin 3 → ℝ} {q : ℝ → Fin 3 → E} {I : Set ℝ}
    (hopen : IsOpen I) (hsol : IsNewtonianSolutionOn m q I)
    (h01 : HasConstantDistanceOn q I 0 1) (h02 : HasConstantDistanceOn q I 0 2)
    {t : ℝ} (ht : t ∈ I) :
    threeBodyLinRHS12 (m 2) ‖q t 0 - q t 1‖ ‖q t 0 - q t 2‖ ‖q t 1 - q t 2‖
        (coordRho (q t) (velCurve q t) 0 1) (coordG (q t) (velCurve q t) 1 2) = 0 ∧
      threeBodyLinRHS13 (m 1) ‖q t 0 - q t 1‖ ‖q t 0 - q t 2‖ ‖q t 1 - q t 2‖
        (coordRho (q t) (velCurve q t) 0 1) (coordG (q t) (velCurve q t) 1 2) = 0 := by
  obtain ⟨hg01, hdd01⟩ := coordGDdotRHS_eq_zero_of_hasConstantDistanceOn hopen hsol h01 ht
  obtain ⟨hg02, hdd02⟩ := coordGDdotRHS_eq_zero_of_hasConstantDistanceOn hopen hsol h02 ht
  rw [← coordGDdotRHS_threeBody_zero_one m (q t) (velCurve q t) (hsol.isCollisionFree ht)
      hg01 hg02,
    ← coordGDdotRHS_threeBody_zero_two m (q t) (velCurve q t) (hsol.isCollisionFree ht)
      hg01 hg02]
  exact ⟨hdd01, hdd02⟩

end ThreeBodyLinearSystem

/-! ### 2. Determinant polynomial and elimination (`Unhinged8.tex:426-428`) -/

section DeterminantPolynomial

/-- Cleared determinant polynomial $p(x) = 8 x^6 - 5 (r_{12}^3 + r_{13}^3) x^3 +
3 (r_{12}^2 - r_{13}^2)(r_{13}^3 - r_{12}^3) x + 2 r_{12}^3 r_{13}^3$ of `\label{eq_le3bp}`. -/
noncomputable def threeBodyDetPoly (r12 r13 : ℝ) : Polynomial ℝ :=
  C 8 * X ^ 6 - C (5 * (r12 ^ 3 + r13 ^ 3)) * X ^ 3 +
    C (3 * (r12 ^ 2 - r13 ^ 2) * (r13 ^ 3 - r12 ^ 3)) * X + C (2 * r12 ^ 3 * r13 ^ 3)

lemma threeBodyDetPoly_def (r12 r13 : ℝ) :
    threeBodyDetPoly r12 r13 =
      C 8 * X ^ 6 - C (5 * (r12 ^ 3 + r13 ^ 3)) * X ^ 3 +
        C (3 * (r12 ^ 2 - r13 ^ 2) * (r13 ^ 3 - r12 ^ 3)) * X + C (2 * r12 ^ 3 * r13 ^ 3) := by
  rfl

@[simp]
lemma threeBodyDetPoly_eval (r12 r13 x : ℝ) :
    (threeBodyDetPoly r12 r13).eval x =
      8 * x ^ 6 - 5 * (r12 ^ 3 + r13 ^ 3) * x ^ 3 +
        3 * (r12 ^ 2 - r13 ^ 2) * (r13 ^ 3 - r12 ^ 3) * x + 2 * r12 ^ 3 * r13 ^ 3 := by
  simp [threeBodyDetPoly_def]

lemma threeBodyDetPoly_coeff_six (r12 r13 : ℝ) : (threeBodyDetPoly r12 r13).coeff 6 = 8 := by
  rw [threeBodyDetPoly_def]
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num

/-- For every choice of $r_{12}, r_{13} \in \mathbb{R}$, `threeBodyDetPoly r12 r13` is nonzero
since its degree-6 coefficient is $8 \ne 0$. -/
theorem threeBodyDetPoly_ne_zero (r12 r13 : ℝ) : threeBodyDetPoly r12 r13 ≠ 0 := fun h ↦ by
  have hc := congrArg (fun p : Polynomial ℝ ↦ p.coeff 6) h
  rw [threeBodyDetPoly_coeff_six, coeff_zero] at hc; norm_num at hc

/-- The cleared degree-8 polynomial $x^2 p(x)$ is likewise nonzero. -/
theorem X_sq_mul_threeBodyDetPoly_ne_zero (r12 r13 : ℝ) :
    X ^ 2 * threeBodyDetPoly r12 r13 ≠ 0 :=
  mul_ne_zero (pow_ne_zero 2 X_ne_zero) (threeBodyDetPoly_ne_zero r12 r13)

/-- Exact determinant elimination identity for `\label{eq_le3bp}`: eliminating $\rho_{12}$ between
`threeBodyLinRHS12` and `threeBodyLinRHS13` isolates `g23` times the determinant. -/
theorem threeBodyLinRHS_det_identity {m2 m3 r12 r13 x rho12 g23 : ℝ}
    (hr12 : r12 ≠ 0) (hr13 : r13 ≠ 0) (hx : x ≠ 0) :
    (2 * m3 * (r13⁻¹ ^ 3 - x⁻¹ ^ 3)) * threeBodyLinRHS13 m2 r12 r13 x rho12 g23 -
        (2 * m2 * (x⁻¹ ^ 3 - r12⁻¹ ^ 3)) * threeBodyLinRHS12 m3 r12 r13 x rho12 g23 =
      m2 * m3 * r12⁻¹ ^ 3 * r13⁻¹ ^ 3 * x⁻¹ ^ 6 * (threeBodyDetPoly r12 r13).eval x * g23 := by
  rw [threeBodyLinRHS12_def, threeBodyLinRHS13_def, threeBodyDetPoly_eval]
  field_simp [hr12, hr13, hx]
  ring

/-- **Determinant elimination (`Unhinged8.tex:426-428`)**: if $r_{12}, r_{13}, x \ne 0$,
$m_2, m_3 > 0$, $(\rho_{12}, g_{23})$ solves `\label{eq_le3bp}`, and $g_{23} \ne 0$, then
`(threeBodyDetPoly r12 r13).eval x = 0`. -/
theorem eval_threeBodyDetPoly_eq_zero_of_linRHS {m2 m3 r12 r13 x rho12 g23 : ℝ}
    (hr12 : r12 ≠ 0) (hr13 : r13 ≠ 0) (hx : x ≠ 0) (hm2 : 0 < m2) (hm3 : 0 < m3)
    (h12 : threeBodyLinRHS12 m3 r12 r13 x rho12 g23 = 0)
    (h13 : threeBodyLinRHS13 m2 r12 r13 x rho12 g23 = 0) (hg23 : g23 ≠ 0) :
    (threeBodyDetPoly r12 r13).eval x = 0 := by
  have hid := threeBodyLinRHS_det_identity (m2 := m2) (m3 := m3) (rho12 := rho12) (g23 := g23)
    hr12 hr13 hx
  rw [h12, h13, mul_zero, mul_zero, sub_self] at hid
  have hfac : m2 * m3 * r12⁻¹ ^ 3 * r13⁻¹ ^ 3 * x⁻¹ ^ 6 ≠ 0 := by
    simp [hr12, hr13, hx, hm2.ne', hm3.ne']
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hid.symm).resolve_right hg23)).resolve_left hfac

end DeterminantPolynomial

/-! ### 3. The three-body unhinged theorem and celestial rigidity bound -/

section UnhingedThreeBody

/-- **Three-body unhinged lemma (`Unhinged8.tex:428-429`)**: along any positive-mass Newtonian
three-body solution in a real inner-product space on an open preconnected set $I \subseteq
\mathbb{R}$, if $r_{01}$ and $r_{02}$ are constant on $I$, then $r_{12}$ is constant on $I$. -/
theorem hasConstantDistanceOn_of_two_const_threeBody {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : Fin 3 → ℝ} {q : ℝ → Fin 3 → E} {I : Set ℝ}
    (hm : ∀ i, 0 < m i) (hopen : IsOpen I) (hconn : IsPreconnected I)
    (hsol : IsNewtonianSolutionOn m q I)
    (h01 : HasConstantDistanceOn q I 0 1) (h02 : HasConstantDistanceOn q I 0 2) :
    HasConstantDistanceOn q I 1 2 := by
  by_cases hIne : I.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hIne
    set r12 := ‖q t₀ 0 - q t₀ 1‖; set r13 := ‖q t₀ 0 - q t₀ 2‖
    have hr12 := (hsol.isCollisionFree ht₀).norm_sub_ne_zero (by decide : (0 : Fin 3) ≠ 1)
    have hr13 := (hsol.isCollisionFree ht₀).norm_sub_ne_zero (by decide : (0 : Fin 3) ≠ 2)
    refine hasConstantDistanceOn_of_eval_dist_eq_zero hopen hconn hsol
      (threeBodyDetPoly_ne_zero r12 r13) fun t ht hg12 ↦ ?_
    obtain ⟨hlin12, hlin13⟩ :=
      threeBodyLinRHS_eq_zero_of_hasConstantDistanceOn hopen hsol h01 h02 ht
    rw [hasConstantDistanceOn_iff.mp h01 t ht t₀ ht₀,
      hasConstantDistanceOn_iff.mp h02 t ht t₀ ht₀] at hlin12 hlin13
    exact eval_threeBodyDetPoly_eq_zero_of_linRHS hr12 hr13
      ((hsol.isCollisionFree ht).norm_sub_ne_zero (by decide)) (hm 1) (hm 2) hlin12 hlin13 hg12
  · rw [Set.not_nonempty_iff_eq_empty.mp hIne, hasConstantDistanceOn_iff]
    exact fun s hs ↦ absurd hs (Set.notMem_empty s)

private lemma isRelativeEquilibriumDistOn_of_const_01_02 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : Fin 3 → ℝ} {q : ℝ → Fin 3 → E} {I : Set ℝ}
    (hm : ∀ i, 0 < m i) (hopen : IsOpen I) (hconn : IsPreconnected I)
    (hsol : IsNewtonianSolutionOn m q I)
    (h01 : HasConstantDistanceOn q I 0 1) (h02 : HasConstantDistanceOn q I 0 2) :
    IsRelativeEquilibriumDistOn q I := by
  have h12 := hasConstantDistanceOn_of_two_const_threeBody hm hopen hconn hsol h01 h02
  rw [isRelativeEquilibriumDistOn_iff]; intro i j
  fin_cases i <;> fin_cases j <;> first
    | exact hasConstantDistanceOn_self _ _ _ | exact h01 | exact h01.symm
    | exact h02 | exact h02.symm | exact h12 | exact h12.symm

private lemma isRelativeEquilibriumDistOn_of_const_01_12 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : Fin 3 → ℝ} {q : ℝ → Fin 3 → E} {I : Set ℝ}
    (hm : ∀ i, 0 < m i) (hopen : IsOpen I) (hconn : IsPreconnected I)
    (hsol : IsNewtonianSolutionOn m q I)
    (h01 : HasConstantDistanceOn q I 0 1) (h12 : HasConstantDistanceOn q I 1 2) :
    IsRelativeEquilibriumDistOn q I := by
  let σ : Fin 3 ≃ Fin 3 := Equiv.swap 0 1
  rw [← isRelativeEquilibriumDistOn_comp_equiv σ]
  refine isRelativeEquilibriumDistOn_of_const_01_02 (fun i ↦ hm (σ i)) hopen hconn
    ((isNewtonianSolutionOn_comp_equiv σ).mpr hsol) ?_ ?_
  · rw [hasConstantDistanceOn_comp_equiv]; exact h01.symm
  · rw [hasConstantDistanceOn_comp_equiv]; exact h12

private lemma isRelativeEquilibriumDistOn_of_const_02_12 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : Fin 3 → ℝ} {q : ℝ → Fin 3 → E} {I : Set ℝ}
    (hm : ∀ i, 0 < m i) (hopen : IsOpen I) (hconn : IsPreconnected I)
    (hsol : IsNewtonianSolutionOn m q I)
    (h02 : HasConstantDistanceOn q I 0 2) (h12 : HasConstantDistanceOn q I 1 2) :
    IsRelativeEquilibriumDistOn q I := by
  let σ : Fin 3 ≃ Fin 3 := Equiv.swap 0 2
  rw [← isRelativeEquilibriumDistOn_comp_equiv σ]
  refine isRelativeEquilibriumDistOn_of_const_01_02 (fun i ↦ hm (σ i)) hopen hconn
    ((isNewtonianSolutionOn_comp_equiv σ).mpr hsol) ?_ ?_
  · rw [hasConstantDistanceOn_comp_equiv]; exact h12.symm
  · rw [hasConstantDistanceOn_comp_equiv]; exact h02.symm

private lemma fin3_pair_const {E : Type*} [NormedAddCommGroup E] {q : ℝ → Fin 3 → E}
    {I : Set ℝ} {a b : Fin 3} (hab : a ≠ b) (h : HasConstantDistanceOn q I a b) :
    (((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) ∧ HasConstantDistanceOn q I 0 1) ∨
    (((a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)) ∧ HasConstantDistanceOn q I 0 2) ∨
    (((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) ∧ HasConstantDistanceOn q I 1 2) := by
  rcases (by decide : ∀ s : Fin 3, s = 0 ∨ s = 1 ∨ s = 2) a with rfl | rfl | rfl <;>
    rcases (by decide : ∀ s : Fin 3, s = 0 ∨ s = 1 ∨ s = 2) b with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hab
    | exact Or.inl ⟨by decide, h⟩ | exact Or.inl ⟨by decide, h.symm⟩
    | exact Or.inr (Or.inl ⟨by decide, h⟩) | exact Or.inr (Or.inl ⟨by decide, h.symm⟩)
    | exact Or.inr (Or.inr ⟨by decide, h⟩) | exact Or.inr (Or.inr ⟨by decide, h.symm⟩)

/-- **Three-body relative-equilibrium theorem (`Unhinged8.tex:245-247, 428-429`)**: for any
positive-mass Newtonian three-body solution on an open preconnected set $I \subseteq \mathbb{R}$,
if any two distinct pairs maintain constant mutual distance, the motion is a relative equilibrium.
-/
theorem isRelativeEquilibriumDistOn_of_two_const_threeBody {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : Fin 3 → ℝ} {q : ℝ → Fin 3 → E} {I : Set ℝ}
    (hm : ∀ i, 0 < m i) (hopen : IsOpen I) (hconn : IsPreconnected I)
    (hsol : IsNewtonianSolutionOn m q I) {i₁ j₁ i₂ j₂ : Fin 3}
    (hne₁ : i₁ ≠ j₁) (hne₂ : i₂ ≠ j₂)
    (hdiff : ¬ ((i₁ = i₂ ∧ j₁ = j₂) ∨ (i₁ = j₂ ∧ j₁ = i₂)))
    (hc₁ : HasConstantDistanceOn q I i₁ j₁) (hc₂ : HasConstantDistanceOn q I i₂ j₂) :
    IsRelativeEquilibriumDistOn q I := by
  rcases fin3_pair_const hne₁ hc₁ with ⟨p1, c1⟩ | ⟨p1, c1⟩ | ⟨p1, c1⟩ <;>
    rcases fin3_pair_const hne₂ hc₂ with ⟨p2, c2⟩ | ⟨p2, c2⟩ | ⟨p2, c2⟩
  all_goals first
    | exact isRelativeEquilibriumDistOn_of_const_01_02 hm hopen hconn hsol c1 c2
    | exact isRelativeEquilibriumDistOn_of_const_01_02 hm hopen hconn hsol c2 c1
    | exact isRelativeEquilibriumDistOn_of_const_01_12 hm hopen hconn hsol c1 c2
    | exact isRelativeEquilibriumDistOn_of_const_01_12 hm hopen hconn hsol c2 c1
    | exact isRelativeEquilibriumDistOn_of_const_02_12 hm hopen hconn hsol c1 c2
    | exact isRelativeEquilibriumDistOn_of_const_02_12 hm hopen hconn hsol c2 c1
    | (rcases p1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases p2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact absurd (by decide) hdiff)

/-- Non-existence of positive-mass hinged three-body solutions in any real inner-product space on
any open preconnected set $I \subseteq \mathbb{R}$. -/
theorem not_isHingedSolutionOn_threeBody_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (m : Fin 3 → ℝ) (q : ℝ → Fin 3 → E) (I : Set ℝ)
    (hopen : IsOpen I) (hconn : IsPreconnected I) (hm : ∀ i, 0 < m i) :
    ¬ IsHingedSolutionOn m q I := by
  rw [isHingedSolutionOn_iff, isHingedOn_threeBody_iff]
  rintro ⟨hsol, ⟨h01, h02, hnot⟩ | ⟨h01, h12, hnot⟩ | ⟨h02, h12, hnot⟩⟩
  · exact hnot (isRelativeEquilibriumDistOn_iff.mp
      (isRelativeEquilibriumDistOn_of_const_01_02 hm hopen hconn hsol h01 h02) 1 2)
  · exact hnot (isRelativeEquilibriumDistOn_iff.mp
      (isRelativeEquilibriumDistOn_of_const_01_12 hm hopen hconn hsol h01 h12) 0 2)
  · exact hnot (isRelativeEquilibriumDistOn_iff.mp
      (isRelativeEquilibriumDistOn_of_const_02_12 hm hopen hconn hsol h02 h12) 0 1)

/-- **Theorem (`\label{th_unhinged}`, $n = 3$)**: there are no positive-mass hinged three-body
solutions in $\mathbb{R}^d$ on any open preconnected set $I \subseteq \mathbb{R}$. -/
theorem not_isHingedSolutionOn_threeBody (d : ℕ) (m : Fin 3 → ℝ)
    (q : ℝ → Fin 3 → EuclideanSpace ℝ (Fin d)) (I : Set ℝ)
    (hopen : IsOpen I) (hconn : IsPreconnected I) (hm : ∀ i, 0 < m i) :
    ¬ IsHingedSolutionOn m q I :=
  not_isHingedSolutionOn_threeBody_inner m q I hopen hconn hm

/-- Fixing any $2$ mutual distances of a positive-mass Newtonian three-body solution in
$\mathbb{R}^d$ forces a relative equilibrium (`FixesKDistancesForceRelEq 3 d 2`). -/
theorem fixesKDistancesForceRelEq_three_two (d : ℕ) : FixesKDistancesForceRelEq 3 d 2 := by
  rw [fixesKDistancesForceRelEq_def]
  intro m q I _ hopen hconn hm hsol ⟨S, hSsub, hScard, hSconst⟩
  obtain ⟨p₁, hp₁, p₂, hp₂, hpne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have h1 := hSsub hp₁; have h2 := hSsub hp₂
  simp only [pairFinset_def, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  refine isRelativeEquilibriumDistOn_of_two_const_threeBody hm hopen hconn hsol
    (ne_of_lt h1) (ne_of_lt h2) ?_ (hSconst p₁ hp₁) (hSconst p₂ hp₂)
  rintro (⟨hp11, hp22⟩ | ⟨hp12, hp21⟩)
  · exact hpne (Prod.ext hp11 hp22)
  · exact lt_asymm h1 (hp12 ▸ hp21 ▸ h2)

/-- Upper bound $\rho(3, d) \le 2$ for the celestial rigidity number in every dimension $d$. -/
theorem celestialRigidityNumber_three_le_two (d : ℕ) : celestialRigidityNumber 3 d ≤ 2 :=
  celestialRigidityNumber_le_of_fixes (by decide) (fixesKDistancesForceRelEq_three_two d)

end UnhingedThreeBody

/-! ### 4. Zero-mass hinged counterexample and positive-mass non-vacuity witness -/

section CounterexamplesAndNonVacuity

private lemma norm_sq_orthonormal_pair {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v : E} (huu : ⟪u, u⟫_ℝ = 1) (hvv : ⟪v, v⟫_ℝ = 1)
    (huv : ⟪u, v⟫_ℝ = 0) (a b : ℝ) :
    ‖a • u + b • v‖ ^ 2 = a ^ 2 + b ^ 2 := by
  have hvu : ⟪v, u⟫_ℝ = 0 := by rw [real_inner_comm, huv]
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    huu, hvv, huv, hvu]
  ring

private noncomputable def circOrbit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e₀ e₁ : E) (r ω t : ℝ) : E :=
  (r * Real.cos (ω * t)) • e₀ + (r * Real.sin (ω * t)) • e₁

private lemma hasDerivAt_circOrbit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e₀ e₁ : E) (r ω t : ℝ) :
    HasDerivAt (circOrbit e₀ e₁ r ω)
      ((-r * ω * Real.sin (ω * t)) • e₀ + (r * ω * Real.cos (ω * t)) • e₁) t := by
  have hwt : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by simpa using (hasDerivAt_id t).const_mul ω
  have hc : HasDerivAt (fun s : ℝ ↦ r * Real.cos (ω * s)) (-r * ω * Real.sin (ω * t)) t := by
    refine (((Real.hasDerivAt_cos (ω * t)).comp t hwt).const_mul r).congr_deriv ?_; ring
  have hs : HasDerivAt (fun s : ℝ ↦ r * Real.sin (ω * s)) (r * ω * Real.cos (ω * t)) t := by
    refine (((Real.hasDerivAt_sin (ω * t)).comp t hwt).const_mul r).congr_deriv ?_; ring
  exact (hc.smul_const e₀).add (hs.smul_const e₁)

private lemma hasDerivAt_deriv_circOrbit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e₀ e₁ : E) (r ω t : ℝ) :
    HasDerivAt (fun s ↦ deriv (circOrbit e₀ e₁ r ω) s) (-(ω ^ 2) • circOrbit e₀ e₁ r ω t) t := by
  have hwt : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by simpa using (hasDerivAt_id t).const_mul ω
  have h1 : HasDerivAt (fun s : ℝ ↦ -r * ω * Real.sin (ω * s))
      (-r * ω ^ 2 * Real.cos (ω * t)) t := by
    refine (((Real.hasDerivAt_sin (ω * t)).comp t hwt).const_mul (-r * ω)).congr_deriv ?_; ring
  have h2 : HasDerivAt (fun s : ℝ ↦ r * ω * Real.cos (ω * s))
      (-r * ω ^ 2 * Real.sin (ω * t)) t := by
    refine (((Real.hasDerivAt_cos (ω * t)).comp t hwt).const_mul (r * ω)).congr_deriv ?_; ring
  have hd : HasDerivAt (fun s ↦ (-r * ω * Real.sin (ω * s)) • e₀ +
      (r * ω * Real.cos (ω * s)) • e₁) (-(ω ^ 2) • circOrbit e₀ e₁ r ω t) t :=
    ((h1.smul_const e₀).add (h2.smul_const e₁)).congr_deriv (by dsimp only [circOrbit]; module)
  exact hd.congr_of_eventuallyEq (.of_forall fun s ↦ (hasDerivAt_circOrbit e₀ e₁ r ω s).deriv)

private lemma norm_circOrbit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e₀ e₁ : E} (h00 : ⟪e₀, e₀⟫_ℝ = 1) (h11 : ⟪e₁, e₁⟫_ℝ = 1) (h01 : ⟪e₀, e₁⟫_ℝ = 0)
    {r : ℝ} (hr : 0 ≤ r) (ω t : ℝ) :
    ‖circOrbit e₀ e₁ r ω t‖ = r := by
  have hsq : ‖circOrbit e₀ e₁ r ω t‖ ^ 2 = r ^ 2 := by
    rw [circOrbit, norm_sq_orthonormal_pair h00 h11 h01]
    calc (r * Real.cos (ω * t)) ^ 2 + (r * Real.sin (ω * t)) ^ 2
        = r ^ 2 * (Real.cos (ω * t) ^ 2 + Real.sin (ω * t) ^ 2) := by ring
      _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans (by rw [hsq, Real.sqrt_sq hr])

private lemma basisFun2_inner_facts :
    let e₀ := EuclideanSpace.basisFun (Fin 2) ℝ 0
    let e₁ := EuclideanSpace.basisFun (Fin 2) ℝ 1
    ⟪e₀, e₀⟫_ℝ = 1 ∧ ⟪e₁, e₁⟫_ℝ = 1 ∧ ⟪e₀, e₁⟫_ℝ = 0 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  exact ⟨by rw [real_inner_self_eq_norm_sq, b.orthonormal.1 0, one_pow],
    by rw [real_inner_self_eq_norm_sq, b.orthonormal.1 1, one_pow], b.orthonormal.2 (by decide)⟩

/-- **Section-1 zero-mass hinged counterexample (`Unhinged8.tex:248`)**: when $m_0 = m_1 = 0$ and
$m_2 = 1$, placing bodies $0$ and $1$ on coplanar circular Kepler orbits of radii $1$ and $4$
around body $2$ at the origin with angular velocities $1$ and $1/8$ yields a genuine hinged
three-body solution on $\mathbb{R}$. -/
theorem exists_hingedSolutionOn_zero_mass_threeBody :
    ∃ (m : Fin 3 → ℝ) (q : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2)),
      m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 1 ∧ IsHingedSolutionOn m q Set.univ := by
  obtain ⟨h00, h11, h01⟩ := basisFun2_inner_facts
  let e₀ := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let e₁ := EuclideanSpace.basisFun (Fin 2) ℝ 1
  let m : Fin 3 → ℝ := ![0, 0, 1]
  let q : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) := fun t ↦
    ![circOrbit e₀ e₁ 1 1 t, circOrbit e₀ e₁ 4 (1 / 8) t, 0]
  have hnorm0 : ∀ t : ℝ, ‖q t 0‖ = 1 := fun t ↦ norm_circOrbit h00 h11 h01 zero_le_one 1 t
  have hnorm1 : ∀ t : ℝ, ‖q t 1‖ = 4 := fun t ↦ norm_circOrbit h00 h11 h01 (by norm_num) (1 / 8) t
  have hcf : ∀ t : ℝ, IsCollisionFree (q t) := fun t ↦ isCollisionFree_iff.mpr fun i j hij heq ↦ by
    have h := congrArg norm heq
    have hnorm2 : ‖q t 2‖ = 0 := by change ‖(0 : EuclideanSpace ℝ (Fin 2))‖ = 0; simp
    rcases (by decide : ∀ s : Fin 3, s = 0 ∨ s = 1 ∨ s = 2) i with rfl | rfl | rfl <;>
      rcases (by decide : ∀ s : Fin 3, s = 0 ∨ s = 1 ∨ s = 2) j with rfl | rfl | rfl <;>
      simp only [hnorm0 t, hnorm1 t, hnorm2] at h <;> first | exact hij rfl | linarith
  have hsol : IsNewtonianSolutionOn m q Set.univ := by
    rw [isNewtonianSolutionOn_iff]; intro t _
    refine ⟨hcf t, fun k ↦ ?_⟩
    rcases (by decide : ∀ s : Fin 3, s = 0 ∨ s = 1 ∨ s = 2) k with rfl | rfl | rfl
    · refine ⟨(hasDerivAt_circOrbit e₀ e₁ 1 1 t).differentiableAt, ?_⟩
      have hgrad : newtonianGrad m (q t) 0 = -((1 : ℝ) ^ 2) • q t 0 := by
        rw [newtonianGrad_apply_eq_sum_univ, Fin.sum_univ_three]
        have hm1 : m 1 = 0 := rfl; have hm2 : m 2 = 1 := rfl; have hq2 : q t 2 = 0 := rfl
        rw [sub_self, smul_zero, zero_add, hm1, zero_div, zero_smul, zero_add, hm2, hq2,
          sub_zero, hnorm0 t]; module
      rw [hgrad]; exact hasDerivAt_deriv_circOrbit e₀ e₁ 1 1 t
    · refine ⟨(hasDerivAt_circOrbit e₀ e₁ 4 (1 / 8) t).differentiableAt, ?_⟩
      have hgrad : newtonianGrad m (q t) 1 = -((1 / 8 : ℝ) ^ 2) • q t 1 := by
        rw [newtonianGrad_apply_eq_sum_univ, Fin.sum_univ_three]
        have hm0 : m 0 = 0 := rfl; have hm2 : m 2 = 1 := rfl; have hq2 : q t 2 = 0 := rfl
        rw [sub_self, smul_zero, add_zero, hm0, zero_div, zero_smul, zero_add, hm2, hq2,
          sub_zero, hnorm1 t]; module
      rw [hgrad]; exact hasDerivAt_deriv_circOrbit e₀ e₁ 4 (1 / 8) t
    · refine ⟨(hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2))).differentiableAt, ?_⟩
      have hgrad : newtonianGrad m (q t) 2 = 0 := by
        rw [newtonianGrad_apply_eq_sum_univ, Fin.sum_univ_three]
        have hm0 : m 0 = 0 := rfl; have hm1 : m 1 = 0 := rfl
        rw [hm0, hm1, zero_div, zero_smul, zero_div, zero_smul, sub_self, smul_zero,
          add_zero, add_zero]
      rw [hgrad, show (fun s : ℝ ↦ deriv (fun u ↦ q u 2) s) = fun _ ↦ 0 from
        funext fun s ↦ (hasDerivAt_const s (0 : EuclideanSpace ℝ (Fin 2))).deriv]
      exact hasDerivAt_const t 0
  have hconst_origin : ∀ {k : Fin 3} {r : ℝ}, (∀ t, ‖q t k‖ = r) →
      HasConstantDistanceOn q Set.univ k 2 := fun hk ↦
    hasConstantDistanceOn_iff.mpr fun s _ t _ ↦ by
      rw [show q s 2 = 0 from rfl, show q t 2 = 0 from rfl, sub_zero, sub_zero, hk s, hk t]
  have hnot01 : ¬ HasConstantDistanceOn q Set.univ 0 1 := by
    rw [hasConstantDistanceOn_iff]; intro hconst
    have hsq := congrArg (fun r : ℝ ↦ r ^ 2)
      (hconst 0 (Set.mem_univ 0) (4 * Real.pi) (Set.mem_univ _))
    have h0_val : q 0 0 - q 0 1 = (-3 : ℝ) • e₀ + (0 : ℝ) • e₁ := by
      dsimp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, circOrbit]
      simp only [mul_zero, Real.cos_zero, Real.sin_zero, mul_one, zero_smul, add_zero]; module
    have h4pi_val : q (4 * Real.pi) 0 - q (4 * Real.pi) 1 = (1 : ℝ) • e₀ + (-4 : ℝ) • e₁ := by
      dsimp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, circOrbit]
      rw [show (1 : ℝ) * (4 * Real.pi) = 2 * (2 * Real.pi) by ring,
        show (1 / 8 : ℝ) * (4 * Real.pi) = Real.pi / 2 by ring, Real.cos_two_mul,
        Real.sin_two_mul, Real.cos_two_pi, Real.sin_two_pi, Real.cos_pi_div_two,
        Real.sin_pi_div_two]
      module
    rw [h0_val, h4pi_val, norm_sq_orthonormal_pair h00 h11 h01,
      norm_sq_orthonormal_pair h00 h11 h01] at hsq
    norm_num at hsq
  exact ⟨m, q, rfl, rfl, rfl, isHingedSolutionOn_iff.mpr ⟨hsol, isHingedOn_threeBody_iff.mpr
    (Or.inr (Or.inr ⟨hconst_origin hnorm0, hconst_origin hnorm1, hnot01⟩))⟩⟩

private lemma hasDerivAt_deriv_linComb_uv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : ℝ → E} (hu : ∀ t, HasDerivAt u (v t) t) (hv : ∀ t, HasDerivAt v (-u t) t)
    (a b t : ℝ) :
    DifferentiableAt ℝ (fun s ↦ a • u s + b • v s) t ∧
      HasDerivAt (fun s ↦ deriv (fun r ↦ a • u r + b • v r) s) (-(a • u t + b • v t)) t := by
  have hd1 : ∀ s, HasDerivAt (fun r ↦ a • u r + b • v r) (a • v s + b • (-u s)) s := fun s ↦
    ((hu s).const_smul a).add ((hv s).const_smul b)
  refine ⟨(hd1 t).differentiableAt, ?_⟩
  have hdeq : (fun s ↦ deriv (fun r ↦ a • u r + b • v r) s) =
      fun s ↦ a • v s + b • (-u s) := funext fun s ↦ (hd1 s).deriv
  rw [hdeq]; exact (((hv t).const_smul a).add ((hu t).neg.const_smul b)).congr_deriv (by module)

/-- Positive-mass non-vacuity witness for `IsRelativeEquilibriumDistOn` in dimension $2$: with
masses $m_i = \sqrt{3}$, the rotating unit-radius equilateral triangle is a Newtonian
three-body relative equilibrium on $\mathbb{R}$. -/
theorem exists_positive_mass_relEq_threeBody :
    ∃ (m : Fin 3 → ℝ) (q : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2)),
      (∀ i, 0 < m i) ∧ IsNewtonianSolutionOn m q Set.univ ∧
        IsRelativeEquilibriumDistOn q Set.univ := by
  obtain ⟨h00, h11, h01⟩ := basisFun2_inner_facts
  let e₀ := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let e₁ := EuclideanSpace.basisFun (Fin 2) ℝ 1
  let u : ℝ → EuclideanSpace ℝ (Fin 2) := circOrbit e₀ e₁ 1 1
  let v : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (-Real.sin t) • e₀ + Real.cos t • e₁
  have hu_deriv : ∀ t, HasDerivAt u (v t) t := fun t ↦ by
    simpa [u, v] using hasDerivAt_circOrbit e₀ e₁ 1 1 t
  have hv_deriv : ∀ t, HasDerivAt v (-u t) t := fun t ↦
    (((Real.hasDerivAt_sin t).neg.smul_const e₀).add
      ((Real.hasDerivAt_cos t).smul_const e₁)).congr_deriv (by dsimp only [u, circOrbit]; module)
  have huu : ∀ t, ⟪u t, u t⟫_ℝ = 1 := fun t ↦ by
    rw [real_inner_self_eq_norm_sq, norm_circOrbit h00 h11 h01 zero_le_one 1 t, one_pow]
  have hvv : ∀ t, ⟪v t, v t⟫_ℝ = 1 := fun t ↦ by
    rw [real_inner_self_eq_norm_sq, norm_sq_orthonormal_pair h00 h11 h01, neg_sq, add_comm,
      Real.cos_sq_add_sin_sq]
  have huv : ∀ t, ⟪u t, v t⟫_ℝ = 0 := fun t ↦ by
    have h10 : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm, h01]
    dsimp only [u, v, circOrbit]
    simp only [one_mul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right]
    rw [h00, h11, h01, h10]; ring
  let s3 : ℝ := Real.sqrt 3
  have hs3_pos : 0 < s3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let m : Fin 3 → ℝ := fun _ ↦ s3
  let q : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) := fun t ↦
    ![u t, (-(1 / 2 : ℝ)) • u t + (s3 / 2) • v t, (-(1 / 2 : ℝ)) • u t + (-(s3 / 2)) • v t]
  have hsub : ∀ {t a b : ℝ}, ‖a • u t + b • v t‖ ^ 2 = a ^ 2 + b ^ 2 := fun {t a b} ↦
    norm_sq_orthonormal_pair (huu t) (hvv t) (huv t) a b
  have h01_d : ∀ t, ‖q t 0 - q t 1‖ = s3 := fun t ↦ (Real.sqrt_sq (norm_nonneg _)).symm.trans <| by
    rw [show q t 0 - q t 1 = (3 / 2 : ℝ) • u t + (-(s3 / 2)) • v t by dsimp [q]; module,
      hsub, show (3 / 2 : ℝ) ^ 2 + (-(s3 / 2)) ^ 2 = s3 ^ 2 by linarith [hs3_sq],
      Real.sqrt_sq hs3_pos.le]
  have h02_d : ∀ t, ‖q t 0 - q t 2‖ = s3 := fun t ↦ (Real.sqrt_sq (norm_nonneg _)).symm.trans <| by
    rw [show q t 0 - q t 2 = (3 / 2 : ℝ) • u t + (s3 / 2) • v t by dsimp [q]; module,
      hsub, show (3 / 2 : ℝ) ^ 2 + (s3 / 2) ^ 2 = s3 ^ 2 by linarith [hs3_sq],
      Real.sqrt_sq hs3_pos.le]
  have h12_d : ∀ t, ‖q t 1 - q t 2‖ = s3 := fun t ↦ (Real.sqrt_sq (norm_nonneg _)).symm.trans <| by
    rw [show q t 1 - q t 2 = (0 : ℝ) • u t + s3 • v t by dsimp [q]; module,
      hsub, show (0 : ℝ) ^ 2 + s3 ^ 2 = s3 ^ 2 by ring, Real.sqrt_sq hs3_pos.le]
  have hdist : ∀ (t : ℝ) {i j : Fin 3}, i ≠ j → ‖q t i - q t j‖ = s3 := fun t i j hij ↦ by
    rcases (by decide : ∀ s : Fin 3, s = 0 ∨ s = 1 ∨ s = 2) i with rfl | rfl | rfl <;>
      rcases (by decide : ∀ s : Fin 3, s = 0 ∨ s = 1 ∨ s = 2) j with rfl | rfl | rfl <;>
      first
        | exact absurd rfl hij | exact h01_d t | exact h02_d t | exact h12_d t
        | exact (norm_sub_rev _ _).trans (h01_d t) | exact (norm_sub_rev _ _).trans (h02_d t)
        | exact (norm_sub_rev _ _).trans (h12_d t)
  have hcf : ∀ t : ℝ, IsCollisionFree (q t) := fun t ↦ isCollisionFree_iff.mpr fun i j hij heq ↦ by
    have h0 : ‖q t i - q t j‖ = 0 := by rw [heq, sub_self, norm_zero]
    rw [hdist t hij] at h0; exact hs3_pos.ne' h0
  have hsum_zero : ∀ t : ℝ, q t 0 + q t 1 + q t 2 = 0 := fun t ↦ by dsimp [q]; module
  have hs3_cube : s3 / s3 ^ 3 = 1 / 3 := by rw [← hs3_sq]; field_simp [hs3_pos.ne']
  have hgrad_neg : ∀ (t : ℝ) (k : Fin 3), newtonianGrad m (q t) k = -q t k := fun t k ↦ by
    rw [newtonianGrad_apply]
    have hterm : ∀ j ∈ Finset.univ.erase k,
        (m j / ‖q t k - q t j‖ ^ 3) • (q t j - q t k) = (1 / 3 : ℝ) • (q t j - q t k) := by
      intro j hj; rw [hdist t (Finset.mem_erase.mp hj).1.symm]
      change (s3 / s3 ^ 3) • (q t j - q t k) = _; rw [hs3_cube]
    have hsum : ∑ x ∈ Finset.univ.erase k, (q t x - q t k) = -((3 : ℝ) • q t k) := by
      have hu : ∑ x : Fin 3, (q t x - q t k) = -((3 : ℝ) • q t k) := by
        rw [Finset.sum_sub_distrib, Fin.sum_univ_three, hsum_zero t, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ 3, Nat.cast_ofNat,
          zero_sub]
      rw [← zero_add (∑ x ∈ Finset.univ.erase k, _), ← sub_self (q t k),
        Finset.add_sum_erase Finset.univ (fun x ↦ q t x - q t k) (Finset.mem_univ k), hu]
    rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, hsum]; module
  have hsol : IsNewtonianSolutionOn m q Set.univ := by
    rw [isNewtonianSolutionOn_iff]; intro t _; refine ⟨hcf t, fun k ↦ ?_⟩; rw [hgrad_neg t k]
    rcases (by decide : ∀ s : Fin 3, s = 0 ∨ s = 1 ∨ s = 2) k with rfl | rfl | rfl
    · simpa [q] using hasDerivAt_deriv_linComb_uv hu_deriv hv_deriv 1 0 t
    · simpa [q] using hasDerivAt_deriv_linComb_uv hu_deriv hv_deriv (-(1 / 2 : ℝ)) (s3 / 2) t
    · simpa [q] using hasDerivAt_deriv_linComb_uv hu_deriv hv_deriv (-(1 / 2 : ℝ)) (-(s3 / 2)) t
  refine ⟨m, q, fun _ ↦ hs3_pos, hsol, isRelativeEquilibriumDistOn_iff.mpr fun i j ↦ ?_⟩
  rw [hasConstantDistanceOn_iff]; intro s _ t _
  by_cases hij : i = j
  · subst hij; simp
  · rw [hdist s hij, hdist t hij]

end CounterexamplesAndNonVacuity

end Papers.arxiv_2407_17812
