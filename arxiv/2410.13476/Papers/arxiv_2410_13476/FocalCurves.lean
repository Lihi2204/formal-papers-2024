module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. L. Dinkova, R. P. Encheva, A. A. Ali,
   "Focal Curves of Closed Toroidal Curves", arXiv:2410.13476 (v1),
   https://arxiv.org/abs/2410.13476. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_13476.CylindricalFrenet

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Euclidean.Angle.Unoriented.CrossProduct

/-!
# Focal Curvatures and Generalized Focal Curves via the Base Curve

This module formalizes Theorems 4.2 and 4.3 of Dinkova, Encheva, and Ali (`arXiv:2410.13476v1`),
expressing the focal curvatures $c_1(t), c_2(t)$ of a cylindrical curve
$\gamma(t) = \alpha(t) + f(t)\vec{e}_3$, its focal curve $C_\gamma(t) = \beta(t) +
\tilde{f}(t)\vec{e}_3$, and the generalized focal curve $\beta(t)$ of the base plane curve
$\alpha$ in terms of $\alpha$, its signed curvature $K$, its speed $\dot{s} = \|\dot{\alpha}\|$,
and the height function $f$. It also includes a concrete circle counterexample demonstrating the
missing exponent $3$ in Eq. `(12)` (`\eqref{c1}`) of Theorem 4.2.

## Main declarations

- `Papers.arxiv_2410_13476.focalCurvatureOne_cylindricalCurve`: Theorem 4.2, Eq. `(12)`
  (`\eqref{c1}`, repaired with numerator $(\sqrt{\dot{s}^2 + \dot{f}^2})^3$).
- `Papers.arxiv_2410_13476.erratum_eq_c1_counterexample`: circle counterexample proving that the
  literal printed numerator $\sqrt{\dot{s}^2 + \dot{f}^2}$ in Eq. `(12)` disagrees with $c_1(0)$.
- `Papers.arxiv_2410_13476.focalCurvatureTwo_cylindricalCurve`: Theorem 4.2, Eq. `(13)`
  (`\eqref{c2}`).
- `Papers.arxiv_2410_13476.generalizedFocalCurve_cylindricalCurve`,
  `Papers.arxiv_2410_13476.focalElevation_cylindricalCurve`: Theorem 4.3
  (`\label{focal via base curve}`, Eqs. `(14)` and `(15)`).

## Source correspondence

- Section 4, Theorem 4.2 (`\label{rel.euc.foc.cur.}`, Eqs. `\eqref{c1}`–`\eqref{c2}`):
  `focalCurvatureOne_cylindricalCurve`, `focalCurvatureTwo_cylindricalCurve`.
- Section 4, Theorem 4.3 (`\label{focal via base curve}`, Eqs. `\eqref{beta}`–`\eqref{f tilde}`):
  `generalizedFocalCurve_cylindricalCurve`, `focalElevation_cylindricalCurve`.

## Formalization Notes

In Theorem 4.2, Eq. `(12)` (`\eqref{c1}`), the numerator is printed as $\sqrt{\dot{s}^2 +
\dot{f}^2}$ instead of $(\sqrt{\dot{s}^2 + \dot{f}^2})^3$ (since $\varkappa_\gamma =
\sqrt{D} / (\sqrt{\dot{s}^2 + \dot{f}^2})^3$ by Eq. `(6)`, its reciprocal $c_1 = 1/\varkappa_\gamma$
carries the third power, which is also the expression differentiated to obtain Eq. `(13)`). See
`erratum_eq_c1_counterexample` and `README.md#formalization-notes`.
-/

public section

open Filter Topology WithLp
open scoped ContDiff Matrix RealInnerProductSpace

namespace Papers.arxiv_2410_13476

/-! ### Theorem 4.2: Focal Curvatures via the Base Curve -/

/-- Theorem 4.2, Eq. `(12)` (`\eqref{c1}`, repaired): first focal curvature
$c_1(t) = 1/\varkappa_\gamma(t)$ of $\gamma(t) = \alpha(t) + f(t)\vec{e}_3$ in terms of
$\dot{s}, K, \dot{\alpha}, \ddot{\alpha}, \dot{f}, \ddot{f}$. -/
theorem focalCurvatureOne_cylindricalCurve {α : ℝ → EuclideanSpace ℝ (Fin 2)} {f : ℝ → ℝ} {t : ℝ}
    (hα : ContDiffAt ℝ 2 α t) (hf : ContDiffAt ℝ 2 f t) (hreg : deriv α t ≠ 0) :
    focalCurvatureOne (cylindricalCurve α f) t =
      (Real.sqrt (‖deriv α t‖ ^ 2 + deriv f t ^ 2)) ^ 3 /
        Real.sqrt (‖deriv α t‖ ^ 6 * EuclideanGeometry.planarSignedCurvature α t ^ 2 +
          ‖deriv (deriv f) t • deriv α t - deriv f t • deriv (deriv α) t‖ ^ 2) := by
  rw [focalCurvatureOne_def, frenetCurvature_cylindricalCurve_curvature hα hf hreg, inv_div]

private lemma hasDerivAt_toLp2_fc {g₁ g₂ : ℝ → ℝ} {g₁' g₂' t : ℝ}
    (hg₁ : HasDerivAt g₁ g₁' t) (hg₂ : HasDerivAt g₂ g₂' t) :
    HasDerivAt (fun s ↦ toLp 2 ![g₁ s, g₂ s]) (toLp 2 ![g₁', g₂']) t := by
  have hfun : (fun s ↦ toLp 2 ![g₁ s, g₂ s]) =
      fun s ↦ g₁ s • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        g₂ s • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext s i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  have hval : toLp 2 ![g₁', g₂'] =
      g₁' • EuclideanSpace.basisFun (Fin 2) ℝ 0 + g₂' • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  rw [hfun, hval]
  exact (hg₁.smul_const _).add (hg₂.smul_const _)

/-- Concrete counterexample on the circle $\alpha(t) = (2\cos t, 2\sin t)$ with height $f(t) = t$
at $t = 0$ demonstrating the missing exponent $3$ in the numerator of Eq. `(12)` (`\eqref{c1}`):
the literal printed expression evaluates to $\sqrt{5}/\sqrt{20} = 1/2$, whereas $c_1(0) = 5/2$. -/
theorem erratum_eq_c1_counterexample :
    let α : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ toLp 2 ![2 * Real.cos t, 2 * Real.sin t]
    let f : ℝ → ℝ := fun t ↦ t
    let printedC1 : ℝ :=
      Real.sqrt (‖deriv α 0‖ ^ 2 + deriv f 0 ^ 2) /
        Real.sqrt (‖deriv α 0‖ ^ 6 * EuclideanGeometry.planarSignedCurvature α 0 ^ 2 +
          ‖deriv (deriv f) 0 • deriv α 0 - deriv f 0 • deriv (deriv α) 0‖ ^ 2)
    deriv α 0 ≠ 0 ∧
    EuclideanGeometry.planarSignedCurvature α 0 ≠ 0 ∧
    printedC1 ≠ focalCurvatureOne (cylindricalCurve α f) 0 := by
  intro α f printedC1
  have hd_fun : deriv α = fun s ↦ toLp 2 ![-(2 * Real.sin s), 2 * Real.cos s] :=
    funext fun s ↦ by
      simpa [mul_neg] using (hasDerivAt_toLp2_fc
        ((Real.hasDerivAt_cos s).const_mul 2) ((Real.hasDerivAt_sin s).const_mul 2)).deriv
  have hdα0 : deriv α 0 = toLp 2 ![0, 2] := by
    rw [hd_fun]; ext i; fin_cases i <;> simp
  have hd2α0 : deriv (deriv α) 0 = toLp 2 ![-2, 0] := by
    rw [hd_fun]
    simpa [mul_neg] using (hasDerivAt_toLp2_fc
      (((Real.hasDerivAt_sin 0).const_mul 2).neg) ((Real.hasDerivAt_cos 0).const_mul 2)).deriv
  have hs0 : ‖deriv α 0‖ = 2 := by
    rw [hdα0]
    have hsq : ‖(toLp 2 ![0, 2] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 2 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_two]; norm_num
    nlinarith [norm_nonneg (toLp 2 ![0, 2] : EuclideanSpace ℝ (Fin 2))]
  have hK0 : EuclideanGeometry.planarSignedCurvature α 0 = 1 / 2 := by
    simpa [α] using EuclideanGeometry.planarSignedCurvature_circle (by norm_num : (0 : ℝ) < 2) 0
  have hreg : deriv α 0 ≠ 0 := by
    intro h; rw [h, norm_zero] at hs0; norm_num at hs0
  have hK_ne : EuclideanGeometry.planarSignedCurvature α 0 ≠ 0 := by
    rw [hK0]; norm_num
  have hα2 : ContDiffAt ℝ 2 α 0 := by
    have hfun : α = fun s ↦ (2 * Real.cos s) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (2 * Real.sin s) • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
      ext s i; fin_cases i <;> simp [α, EuclideanSpace.basisFun_apply]
    rw [hfun]
    exact (((contDiffAt_const.mul Real.contDiff_cos.contDiffAt).smul contDiffAt_const).add
      ((contDiffAt_const.mul Real.contDiff_sin.contDiffAt).smul contDiffAt_const))
  have hf2 : ContDiffAt ℝ 2 f 0 := contDiff_id.contDiffAt
  have hdf0 : deriv f 0 = 1 := congrFun deriv_id'' 0
  have hd2f0 : deriv (deriv f) 0 = 0 := by
    have hd : deriv f = fun _ ↦ (1 : ℝ) := deriv_id''
    rw [hd, deriv_const]
  have hvec_eq : deriv (deriv f) 0 • deriv α 0 - deriv f 0 • deriv (deriv α) 0 =
      toLp 2 ![2, 0] := by
    rw [hd2f0, hdf0, hdα0, hd2α0]
    ext i; fin_cases i <;> simp
  have hnorm_vec : ‖deriv (deriv f) 0 • deriv α 0 - deriv f 0 • deriv (deriv α) 0‖ = 2 := by
    rw [hvec_eq]
    have hsq : ‖(toLp 2 ![2, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 2 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_two]; norm_num
    nlinarith [norm_nonneg (toLp 2 ![2, 0] : EuclideanSpace ℝ (Fin 2))]
  refine ⟨hreg, hK_ne, ?_⟩
  rw [focalCurvatureOne_cylindricalCurve hα2 hf2 hreg]
  dsimp only [printedC1]
  rw [hs0, hK0, hnorm_vec, hdf0]
  have hnum1 : (2 : ℝ) ^ 2 + 1 ^ 2 = 5 := by norm_num
  have hnum2 : (2 : ℝ) ^ 6 * (1 / 2) ^ 2 + 2 ^ 2 = 20 := by norm_num
  rw [hnum1, hnum2]
  intro heq
  have hpos20 : 0 < Real.sqrt 20 := Real.sqrt_pos.mpr (by norm_num)
  have hpos5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h1 := div_left_inj₀ hpos20.ne' |>.mp heq
  have h2 : Real.sqrt 5 * 1 = Real.sqrt 5 * Real.sqrt 5 ^ 2 := by linarith
  have h3 := mul_left_cancel₀ hpos5.ne' h2
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)] at h3
  norm_num at h3

private lemma contDiffAt_cross3 {n : WithTop ℕ∞} {u v : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hu : ContDiffAt ℝ n u t) (hv : ContDiffAt ℝ n v t) :
    ContDiffAt ℝ n (fun s ↦ toLp 2 (ofLp (u s) ⨯₃ ofLp (v s))) t := by
  have hui := contDiffAt_euclidean.mp hu
  have hvi := contDiffAt_euclidean.mp hv
  refine contDiffAt_euclidean.mpr fun i ↦ ?_
  fin_cases i
  · dsimp only [Fin.zero_eta, Fin.isValue, cross_apply, Matrix.cons_val_zero]
    exact ((hui 1).mul (hvi 2)).sub ((hui 2).mul (hvi 1))
  · dsimp only [Fin.mk_one, Fin.isValue, cross_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact ((hui 2).mul (hvi 0)).sub ((hui 0).mul (hvi 2))
  · dsimp only [Fin.reduceFinMk, Fin.isValue, cross_apply, Matrix.cons_val]
    exact ((hui 0).mul (hvi 1)).sub ((hui 1).mul (hvi 0))

/-- Theorem 4.2, Eq. `(13)` (`\eqref{c2}`): second focal curvature
$c_2(t) = c_1'(t) / (\|\dot{\gamma}(t)\|\tau_\gamma(t))$ of
$\gamma(t) = \alpha(t) + f(t)\vec{e}_3$ in terms of $\alpha, f$, their derivatives up to third
order, $\dot{s}$, and $K$. -/
theorem focalCurvatureTwo_cylindricalCurve {α : ℝ → EuclideanSpace ℝ (Fin 2)} {f : ℝ → ℝ} {t : ℝ}
    (hα : ContDiffAt ℝ 3 α t) (hf : ContDiffAt ℝ 3 f t) (hreg : deriv α t ≠ 0)
    (hK : EuclideanGeometry.planarSignedCurvature α t ≠ 0) :
    let A : ℝ → ℝ := fun s ↦ ‖deriv α s‖ ^ 2 + deriv f s ^ 2
    let D : ℝ → ℝ := fun s ↦
      ‖deriv α s‖ ^ 6 * EuclideanGeometry.planarSignedCurvature α s ^ 2 +
        ‖deriv (deriv f) s • deriv α s - deriv f s • deriv (deriv α) s‖ ^ 2
    focalCurvatureTwo (cylindricalCurve α f) t =
      (3 * D t * deriv A t - A t * deriv D t) /
        (2 * Real.sqrt (D t) *
          (deriv (deriv (deriv f)) t * ‖deriv α t‖ ^ 3 *
            EuclideanGeometry.planarSignedCurvature α t -
            ⟪EuclideanGeometry.rot90
              (deriv (deriv f) t • deriv α t - deriv f t • deriv (deriv α) t),
              deriv (deriv (deriv α)) t⟫)) := by
  intro A D
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := cylindricalCurve α f
  have hγ3 : ContDiffAt ℝ 3 γ t := contDiffAt_cylindricalCurve hα hf
  have hα2 : ContDiffAt ℝ 2 α t := hα.of_le (by norm_num)
  have hf2 : ContDiffAt ℝ 2 f t := hf.of_le (by norm_num)
  have hdα : DifferentiableAt ℝ α t := hα.differentiableAt (by norm_num)
  have hdf : DifferentiableAt ℝ f t := hf.differentiableAt (by norm_num)
  have hreg_ev : ∀ᶠ s in nhds t, deriv α s ≠ 0 :=
    ((hα2.derivWithin (m := 1) (by norm_num)).continuousAt).eventually_ne hreg
  have h_ev : ∀ᶠ s in nhds t, ContDiffAt ℝ 2 α s ∧ ContDiffAt ℝ 2 f s ∧ deriv α s ≠ 0 := by
    filter_upwards [hα.eventually (by simp), hf.eventually (by simp), hreg_ev] with s hsα hsf hsr
    exact ⟨hsα.of_le (by norm_num), hsf.of_le (by norm_num), hsr⟩
  have hA_eq : A =ᶠ[nhds t] fun s ↦ ‖deriv γ s‖ ^ 2 := by
    filter_upwards [h_ev] with s ⟨hsα, hsf, _⟩
    exact (norm_sq_deriv_cylindricalCurve
      (hsα.differentiableAt (by norm_num)) (hsf.differentiableAt (by norm_num))).symm
  let W : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun s ↦ toLp 2 (ofLp (deriv γ s) ⨯₃ ofLp (deriv (deriv γ) s))
  have hD_eq : D =ᶠ[nhds t] fun s ↦ ‖W s‖ ^ 2 := by
    filter_upwards [h_ev] with s ⟨hsα, hsf, hsr⟩
    exact (norm_sq_cross_cylindrical_deriv_curvature hsα hsf hsr).symm
  have hd1γ : ContDiffAt ℝ 2 (deriv γ) t := hγ3.derivWithin (m := 2) (by norm_num)
  have hd2γ : ContDiffAt ℝ 1 (deriv (deriv γ)) t := hd1γ.derivWithin (m := 1) (by norm_num)
  have hW1 : ContDiffAt ℝ 1 W t := contDiffAt_cross3 (hd1γ.of_le (by norm_num)) hd2γ
  have hA_diff : DifferentiableAt ℝ A t :=
    ((hd1γ.differentiableAt (by norm_num)).hasDerivAt.norm_sq.differentiableAt
      ).congr_of_eventuallyEq hA_eq
  have hD_diff : DifferentiableAt ℝ D t :=
    ((hW1.differentiableAt one_ne_zero).hasDerivAt.norm_sq.differentiableAt).congr_of_eventuallyEq
      hD_eq
  have hA_pos : 0 < A t := by
    have hα_pos : 0 < ‖deriv α t‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hreg)
    have hf_nonneg : 0 ≤ deriv f t ^ 2 := sq_nonneg _
    dsimp only [A]
    linarith
  have hD_pos : 0 < D t := by
    have h1 : 0 < ‖deriv α t‖ ^ 6 * EuclideanGeometry.planarSignedCurvature α t ^ 2 :=
      mul_pos (pow_pos (norm_pos_iff.mpr hreg) 6) (sq_pos_of_ne_zero hK)
    have h2 : 0 ≤ ‖deriv (deriv f) t • deriv α t - deriv f t • deriv (deriv α) t‖ ^ 2 :=
      sq_nonneg _
    dsimp only [D]
    linarith
  have hc1_ev : focalCurvatureOne γ =ᶠ[nhds t] fun s ↦ (Real.sqrt (A s)) ^ 3 / Real.sqrt (D s) := by
    filter_upwards [h_ev] with s ⟨hsα, hsf, hsr⟩
    exact focalCurvatureOne_cylindricalCurve hsα hsf hsr
  have hnum_deriv : HasDerivAt (fun s ↦ (Real.sqrt (A s)) ^ 3)
      (3 * (Real.sqrt (A t)) ^ 2 * (deriv A t / (2 * Real.sqrt (A t)))) t :=
    ((hA_diff.hasDerivAt.sqrt hA_pos.ne').pow 3).congr_deriv (by
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one])
  have hden_deriv : HasDerivAt (fun s ↦ Real.sqrt (D s))
      (deriv D t / (2 * Real.sqrt (D t))) t :=
    hD_diff.hasDerivAt.sqrt hD_pos.ne'
  have hsD_ne : Real.sqrt (D t) ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
  have hsA_ne : Real.sqrt (A t) ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
  have hc1_deriv : deriv (focalCurvatureOne γ) t =
      (Real.sqrt (A t) * (3 * D t * deriv A t - A t * deriv D t)) /
        (2 * D t * Real.sqrt (D t)) := by
    rw [hc1_ev.deriv_eq]
    change deriv ((fun s ↦ (Real.sqrt (A s)) ^ 3) / fun s ↦ Real.sqrt (D s)) t = _
    rw [(hnum_deriv.div hden_deriv hsD_ne).deriv]
    have hAsq : Real.sqrt (A t) ^ 2 = A t := Real.sq_sqrt hA_pos.le
    have hDsq : Real.sqrt (D t) ^ 2 = D t := Real.sq_sqrt hD_pos.le
    field_simp [hsA_ne, hsD_ne]
    rw [hAsq, hDsq]
    ring
  have hnorm_γ : ‖deriv γ t‖ = Real.sqrt (A t) := norm_deriv_cylindricalCurve hdα hdf
  have hτ_eq : InnerProductGeometry.frenetTorsion γ t =
      (deriv (deriv (deriv f)) t * ‖deriv α t‖ ^ 3 *
        EuclideanGeometry.planarSignedCurvature α t -
        ⟪EuclideanGeometry.rot90
          (deriv (deriv f) t • deriv α t - deriv f t • deriv (deriv α) t),
          deriv (deriv (deriv α)) t⟫) / D t := by
    rw [frenetTorsion_cylindricalCurve hα hf hreg hK]
    have hden_eq : ⟪deriv (deriv α) t, EuclideanGeometry.rot90 (deriv α t)⟫ ^ 2 +
        ‖deriv (deriv f) t • deriv α t - deriv f t • deriv (deriv α) t‖ ^ 2 = D t := by
      dsimp only [D]
      rw [inner_deriv_deriv_rot90_eq_norm_cube_mul_curvature hreg]
      ring
    rw [hden_eq]
    congr 1
    rw [inner_deriv_deriv_rot90_eq_norm_cube_mul_curvature hreg]
    simp only [EuclideanGeometry.rot90_sub, EuclideanGeometry.rot90_smul, inner_sub_left,
      real_inner_smul_left, inner_neg_left]
    ring
  rw [focalCurvatureTwo_def]
  change deriv (focalCurvatureOne γ) t / (‖deriv γ t‖ * InnerProductGeometry.frenetTorsion γ t) = _
  rw [hc1_deriv, hnorm_γ, hτ_eq]
  have hD_ne : D t ≠ 0 := hD_pos.ne'
  set Nτ := deriv (deriv (deriv f)) t * ‖deriv α t‖ ^ 3 *
    EuclideanGeometry.planarSignedCurvature α t -
    ⟪EuclideanGeometry.rot90
      (deriv (deriv f) t • deriv α t - deriv f t • deriv (deriv α) t),
      deriv (deriv (deriv α)) t⟫
  by_cases hNτ : Nτ = 0
  · simp [hNτ]
  · field_simp [hsA_ne, hsD_ne, hD_ne, hNτ]

/-! ### Theorem 4.3: Generalized Focal Curve and Vertical Elevation via the Base Curve -/

/-- Theorem 4.3, Eq. `(14)` (`\eqref{beta}`): explicit
vector-parametric representation of the generalized focal curve $\beta(t)$ of a regular $C^3$
plane curve $\alpha$ associated with $f(t)$. -/
theorem generalizedFocalCurve_cylindricalCurve {α : ℝ → EuclideanSpace ℝ (Fin 2)} {f : ℝ → ℝ}
    {t : ℝ} (hα : ContDiffAt ℝ 2 α t) (hf : ContDiffAt ℝ 2 f t) (hreg : deriv α t ≠ 0)
    (hK : EuclideanGeometry.planarSignedCurvature α t ≠ 0) :
    let γ : ℝ → EuclideanSpace ℝ (Fin 3) := cylindricalCurve α f
    let c1 : ℝ := focalCurvatureOne γ t
    let c2 : ℝ := focalCurvatureTwo γ t
    let s' : ℝ := ‖deriv α t‖
    let K : ℝ := EuclideanGeometry.planarSignedCurvature α t
    let A : ℝ := s' ^ 2 + deriv f t ^ 2
    let D : ℝ := s' ^ 6 * K ^ 2 +
      ‖deriv (deriv f) t • deriv α t - deriv f t • deriv (deriv α) t‖ ^ 2
    generalizedFocalCurve α f t =
      α t + (Real.sqrt A * Real.sqrt D)⁻¹ •
        (c1 • (A • deriv (deriv α) t -
          ((1 / 2 : ℝ) * deriv (fun s ↦ ‖deriv α s‖ ^ 2 + deriv f s ^ 2) t) • deriv α t) -
          (c2 * Real.sqrt A) •
            EuclideanGeometry.rot90
              (deriv (deriv f) t • deriv α t - deriv f t • deriv (deriv α) t)) := by
  intro γ c1 c2 s' K A D
  rw [generalizedFocalCurve_def, focalCurve_def]
  change projPlane (γ t + c1 • InnerProductGeometry.principalNormal γ t +
    c2 • InnerProductGeometry.curveBinormal γ t) = _
  rw [principalNormal_cylindricalCurve hα hf hreg hK,
    curveBinormal_cylindricalCurve hα hf hreg hK]
  simp only [γ, projPlane_add, projPlane_smul, projPlane_cylindricalCurve, projPlane_embedPlane,
    projPlane_e3, projPlane_neg, smul_zero, add_zero]
  have hsA_ne : Real.sqrt A ≠ 0 := by
    refine (Real.sqrt_pos.mpr ?_).ne'
    have hα_pos : 0 < s' ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hreg)
    have hf_nonneg : 0 ≤ deriv f t ^ 2 := sq_nonneg _
    dsimp only [A]
    linarith
  have hsD_ne : Real.sqrt D ≠ 0 := by
    refine (Real.sqrt_pos.mpr ?_).ne'
    have h1 : 0 < s' ^ 6 * K ^ 2 :=
      mul_pos (pow_pos (norm_pos_iff.mpr hreg) 6) (sq_pos_of_ne_zero hK)
    have h2 : 0 ≤ ‖deriv (deriv f) t • deriv α t - deriv f t • deriv (deriv α) t‖ ^ 2 :=
      sq_nonneg _
    dsimp only [D]
    linarith
  ext i
  fin_cases i <;>
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul] <;>
    field_simp [hsA_ne, hsD_ne] <;>
    ring

/-- Theorem 4.3, Eq. `(15)` (`\eqref{f tilde}`): explicit
formula for the vertical coordinate $\tilde{f}(t)$ of the focal curve $C_\gamma(t) = \beta(t) +
\tilde{f}(t)\vec{e}_3$. -/
theorem focalElevation_cylindricalCurve {α : ℝ → EuclideanSpace ℝ (Fin 2)} {f : ℝ → ℝ}
    {t : ℝ} (hα : ContDiffAt ℝ 2 α t) (hf : ContDiffAt ℝ 2 f t) (hreg : deriv α t ≠ 0)
    (hK : EuclideanGeometry.planarSignedCurvature α t ≠ 0) :
    let γ : ℝ → EuclideanSpace ℝ (Fin 3) := cylindricalCurve α f
    let c1 : ℝ := focalCurvatureOne γ t
    let c2 : ℝ := focalCurvatureTwo γ t
    let s' : ℝ := ‖deriv α t‖
    let K : ℝ := EuclideanGeometry.planarSignedCurvature α t
    let A : ℝ := s' ^ 2 + deriv f t ^ 2
    let D : ℝ := s' ^ 6 * K ^ 2 +
      ‖deriv (deriv f) t • deriv α t - deriv f t • deriv (deriv α) t‖ ^ 2
    focalElevation α f t =
      f t + (c1 * (deriv (deriv f) t * s' ^ 2 -
        deriv f t * deriv (fun s ↦ ‖deriv α s‖ ^ 2 / 2) t) +
        c2 * Real.sqrt A * s' ^ 3 * K) /
        (Real.sqrt A * Real.sqrt D) := by
  intro γ c1 c2 s' K A D
  rw [focalElevation_def, focalCurve_def]
  change (γ t + c1 • InnerProductGeometry.principalNormal γ t +
    c2 • InnerProductGeometry.curveBinormal γ t) 2 = _
  rw [principalNormal_cylindricalCurve hα hf hreg hK,
    curveBinormal_cylindricalCurve hα hf hreg hK]
  simp only [γ, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
    cylindricalCurve_apply_two, embedPlane_apply_two, e3_apply_two, mul_one, zero_add]
  have hsA_ne : Real.sqrt A ≠ 0 := by
    refine (Real.sqrt_pos.mpr ?_).ne'
    have hα_pos : 0 < s' ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hreg)
    have hf_nonneg : 0 ≤ deriv f t ^ 2 := sq_nonneg _
    dsimp only [A]
    linarith
  have hsD_ne : Real.sqrt D ≠ 0 := by
    refine (Real.sqrt_pos.mpr ?_).ne'
    have h1 : 0 < s' ^ 6 * K ^ 2 :=
      mul_pos (pow_pos (norm_pos_iff.mpr hreg) 6) (sq_pos_of_ne_zero hK)
    have h2 : 0 ≤ ‖deriv (deriv f) t • deriv α t - deriv f t • deriv (deriv α) t‖ ^ 2 :=
      sq_nonneg _
    dsimp only [D]
    linarith
  field_simp [hsA_ne, hsD_ne]
  ring

end Papers.arxiv_2410_13476
