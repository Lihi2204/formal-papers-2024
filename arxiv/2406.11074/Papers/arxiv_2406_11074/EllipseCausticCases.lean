module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Bor, Mark Spivakovsky, Serge
   Tabachnikov, "Cusps of caustics by reflection in ellipses", arXiv:2406.11074,
   https://arxiv.org/abs/2406.11074, DOI: https://doi.org/10.1112/jlms.70033. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Billiard.ConfocalBilliardMap
public import PaperLib.Dynamics.Billiard.OrientedLineCaustic
public import Papers.arxiv_2406_11074.ArnoldLiouville

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Inflection Preservation for Ellipse Billiard Caustics (Cases 1 and 2 of Theorem 1)

Formalization of Section 2.1 (`\label{prop:int}` instantiated for `Dynamics.ellipseBilliardMap`)
and Section 3, Cases 1 and 2 (`\label{sec:pfone}`: `\label{lemma:tang}` and `\label{lemma:inf}`)
of Bor, Spivakovsky, and Tabachnikov, *Cusps of caustics by reflection in ellipses*
(`main.tex`). Case 3 (axial reflections and `AxisCusps` bridges)
appears in `Papers.arxiv_2406_11074.EllipseAxialCases`.

## Main declarations

* **Elliptic caustic rays, analyticity, and `prop:int`**:
  `Papers.arxiv_2406_11074.ellipseCausticRay`,
  `Papers.arxiv_2406_11074.rayPencilCurve_mem_ellipsePhaseSpace`,
  `Papers.arxiv_2406_11074.iterate_ellipseBilliardMap_mem_ellipsePhaseSpace`,
  `Papers.arxiv_2406_11074.ellipseCausticRay_mem_ellipsePhaseSpace`,
  `Papers.arxiv_2406_11074.confocalParam_iterate_ellipseBilliardMap`,
  `Papers.arxiv_2406_11074.confocalParam_ellipseCausticRay`,
  `Papers.arxiv_2406_11074.analyticAt_iterate_ellipseBilliardMap`,
  `Papers.arxiv_2406_11074.contDiffAt_iterate_ellipseBilliardMap`,
  `Papers.arxiv_2406_11074.analyticAt_ellipseCausticRay`,
  `Papers.arxiv_2406_11074.isPlanarSymplecticAt_iterate_ellipseBilliardMap`,
  `Papers.arxiv_2406_11074.deriv_ellipseCausticRay_ne_zero`,
  `Papers.arxiv_2406_11074.analyticAt_confocalParam`,
  `Papers.arxiv_2406_11074.hasFDerivAt_confocalParam`,
  `Papers.arxiv_2406_11074.fderiv_confocalParam_ne_zero`,
  `Papers.arxiv_2406_11074.prop_int_ellipseBilliard`.
* **Cases 1 & 2 (`lemma:tang`, `lemma:inf`)**:
  `Papers.arxiv_2406_11074.lemma_tang_ellipse`,
  `Papers.arxiv_2406_11074.lemma_tang_hyperbola`,
  `Papers.arxiv_2406_11074.exists_leafTangent_reference_of_confocalParam`,
  `Papers.arxiv_2406_11074.lemma_inf_step`,
  `Papers.arxiv_2406_11074.case_one_two_confocal_inflection`.

## Source correspondence

Corresponds to `main.tex`:
* Section 2.1: `prop_int_ellipseBilliard`.
* Section 3, Cases 1 & 2: `lemma_tang_ellipse`,
  `lemma_tang_hyperbola`, `lemma_inf_step`, `case_one_two_confocal_inflection`.

## Formalization Notes

In `main.tex` Section 3, Case 1 (line 462), the confocal ellipse
parameter is written $b^2 < \lambda_0 < a^2$; the actual range is $0 < \lambda_E(O) < b^2$,
whereas $b^2 < \lambda_H(O) < a^2$ is the confocal hyperbola range (Section 2.1, line 319).
The proofs here apply uniformly on the exact confocal ranges $0 < \lambda_E(O) < b^2$ and
$b^2 < \lambda_H(O) < a^2$.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2406_11074

/-! ### 1. Elliptic caustic rays, phase-space invariance, and `prop:int` -/

section PhaseSpaceAndPropInt

/-- The $n$-th reflected ray curve starting from the oriented-line pencil through
$O \in \mathbb{R}^2$ under `Dynamics.ellipseBilliardMap a b`. -/
noncomputable def ellipseCausticRay (a b : ℝ) (O : EuclideanSpace ℝ (Fin 2)) (n : ℕ) (α : ℝ) :
    ℝ × ℝ :=
  (Dynamics.ellipseBilliardMap a b)^[n] (Dynamics.rayPencilCurve O α)

theorem ellipseCausticRay_def (a b : ℝ) (O : EuclideanSpace ℝ (Fin 2)) (n : ℕ) (α : ℝ) :
    ellipseCausticRay a b O n α =
      (Dynamics.ellipseBilliardMap a b)^[n] (Dynamics.rayPencilCurve O α) := rfl

@[simp, grind =]
theorem ellipseCausticRay_zero (a b : ℝ) (O : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    ellipseCausticRay a b O 0 α = Dynamics.rayPencilCurve O α := rfl

@[simp, grind =]
theorem ellipseCausticRay_succ (a b : ℝ) (O : EuclideanSpace ℝ (Fin 2)) (n : ℕ) (α : ℝ) :
    ellipseCausticRay a b O (n + 1) α =
      Dynamics.ellipseBilliardMap a b (ellipseCausticRay a b O n α) := by
  rw [ellipseCausticRay_def, Function.iterate_succ_apply', ellipseCausticRay_def]

/-- Every ray through an interior point $O$ of the ellipse lies in `Dynamics.ellipsePhaseSpace a b`.
-/
theorem rayPencilCurve_mem_ellipsePhaseSpace {a b : ℝ} (hb : 0 < b) (hba : b ≤ a)
    {O : EuclideanSpace ℝ (Fin 2)} (hO : O ∈ Dynamics.ellipseInterior a b) (α : ℝ) :
    Dynamics.rayPencilCurve O α ∈ Dynamics.ellipsePhaseSpace a b := by
  have ha : 0 < a := lt_of_lt_of_le hb hba
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  have hb2 : 0 < b ^ 2 := sq_pos_of_pos hb
  have hsc := Real.sin_sq_add_cos_sq α
  have hmin : 0 < min (a ^ 2) (b ^ 2) := lt_min ha2 hb2
  rw [Dynamics.mem_ellipseInterior_iff] at hO
  rw [Dynamics.mem_ellipsePhaseSpace_iff, Dynamics.confocalParam_apply,
    Dynamics.rayPencilCurve_fst, Dynamics.rayPencilCurve_snd]
  have hQ : 0 < a ^ 2 * Real.sin α ^ 2 + b ^ 2 * Real.cos α ^ 2 := by
    nlinarith [min_le_left (a ^ 2) (b ^ 2), min_le_right (a ^ 2) (b ^ 2),
      sq_nonneg (Real.sin α), sq_nonneg (Real.cos α)]
  have hdiff : 0 < (a ^ 2 * Real.sin α ^ 2 + b ^ 2 * Real.cos α ^ 2) *
      (1 - (O 0 ^ 2 / a ^ 2 + O 1 ^ 2 / b ^ 2)) := mul_pos hQ (sub_pos.mpr hO)
  have hid : (a ^ 2 * Real.sin α ^ 2 + b ^ 2 * Real.cos α ^ 2) *
      (1 - (O 0 ^ 2 / a ^ 2 + O 1 ^ 2 / b ^ 2)) =
      (a ^ 2 * Real.sin α ^ 2 + b ^ 2 * Real.cos α ^ 2 -
          (O 0 * Real.sin α - O 1 * Real.cos α) ^ 2) -
        (O 0 * b / a * Real.cos α + O 1 * a / b * Real.sin α) ^ 2 := by
    field_simp [ha.ne', hb.ne']; ring
  linarith [sq_nonneg (O 0 * b / a * Real.cos α + O 1 * a / b * Real.sin α)]

/-- Iterates of `Dynamics.ellipseBilliardMap a b` preserve `Dynamics.ellipsePhaseSpace a b`. -/
theorem iterate_ellipseBilliardMap_mem_ellipsePhaseSpace {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (n : ℕ) {r : ℝ × ℝ} (hr : r ∈ Dynamics.ellipsePhaseSpace a b) :
    (Dynamics.ellipseBilliardMap a b)^[n] r ∈ Dynamics.ellipsePhaseSpace a b :=
  (Dynamics.mapsTo_ellipseBilliardMap ha hb).iterate n hr

/-- Every point on `ellipseCausticRay a b O n` lies in `Dynamics.ellipsePhaseSpace a b`. -/
theorem ellipseCausticRay_mem_ellipsePhaseSpace {a b : ℝ} (hb : 0 < b) (hba : b ≤ a)
    {O : EuclideanSpace ℝ (Fin 2)} (hO : O ∈ Dynamics.ellipseInterior a b) (n : ℕ) (α : ℝ) :
    ellipseCausticRay a b O n α ∈ Dynamics.ellipsePhaseSpace a b :=
  iterate_ellipseBilliardMap_mem_ellipsePhaseSpace (lt_of_lt_of_le hb hba) hb n
    (rayPencilCurve_mem_ellipsePhaseSpace hb hba hO α)

/-- Iterates of `Dynamics.ellipseBilliardMap a b` preserve `Dynamics.confocalParam a b`. -/
theorem confocalParam_iterate_ellipseBilliardMap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ)
    {r : ℝ × ℝ} (hr : r ∈ Dynamics.ellipsePhaseSpace a b) :
    Dynamics.confocalParam a b ((Dynamics.ellipseBilliardMap a b)^[n] r) =
      Dynamics.confocalParam a b r := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',
      Dynamics.confocalParam_ellipseBilliardMap ha hb
        (iterate_ellipseBilliardMap_mem_ellipsePhaseSpace ha hb k hr), ih]

/-- Reflected caustic rays preserve `Dynamics.confocalParam a b` for all $n$. -/
theorem confocalParam_ellipseCausticRay {a b : ℝ} (hb : 0 < b) (hba : b ≤ a)
    {O : EuclideanSpace ℝ (Fin 2)} (hO : O ∈ Dynamics.ellipseInterior a b) (n : ℕ) (α : ℝ) :
    Dynamics.confocalParam a b (ellipseCausticRay a b O n α) =
      Dynamics.confocalParam a b (Dynamics.rayPencilCurve O α) :=
  confocalParam_iterate_ellipseBilliardMap (lt_of_lt_of_le hb hba) hb n
    (rayPencilCurve_mem_ellipsePhaseSpace hb hba hO α)

/-- Iterated ellipse billiard maps are real-analytic everywhere on `Dynamics.ellipsePhaseSpace a b`.
-/
theorem analyticAt_iterate_ellipseBilliardMap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ)
    {r : ℝ × ℝ} (hr : r ∈ Dynamics.ellipsePhaseSpace a b) :
    AnalyticAt ℝ ((Dynamics.ellipseBilliardMap a b)^[n]) r := by
  induction n with
  | zero => exact analyticAt_id
  | succ k ih =>
    rw [Function.iterate_succ']
    exact (Dynamics.analyticAt_ellipseBilliardMap ha hb
      (iterate_ellipseBilliardMap_mem_ellipsePhaseSpace ha hb k hr)).comp ih

/-- Iterated ellipse billiard maps are $C^m$ everywhere on `Dynamics.ellipsePhaseSpace a b`. -/
theorem contDiffAt_iterate_ellipseBilliardMap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m : ℕ∞ω)
    (n : ℕ) {r : ℝ × ℝ} (hr : r ∈ Dynamics.ellipsePhaseSpace a b) :
    ContDiffAt ℝ m ((Dynamics.ellipseBilliardMap a b)^[n]) r :=
  (analyticAt_iterate_ellipseBilliardMap ha hb n hr).contDiffAt.of_le le_top

/-- The $n$-th reflected pencil curve `ellipseCausticRay a b O n` is real-analytic everywhere. -/
theorem analyticAt_ellipseCausticRay {a b : ℝ} (hb : 0 < b) (hba : b ≤ a)
    {O : EuclideanSpace ℝ (Fin 2)} (hO : O ∈ Dynamics.ellipseInterior a b) (n : ℕ) (α : ℝ) :
    AnalyticAt ℝ (ellipseCausticRay a b O n) α :=
  (analyticAt_iterate_ellipseBilliardMap (lt_of_lt_of_le hb hba) hb n
    (rayPencilCurve_mem_ellipsePhaseSpace hb hba hO α)).comp
    (Dynamics.analyticAt_rayPencilCurve O α)

private lemma isPlanarSymplecticAt_ellipseBilliardMap {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {r : ℝ × ℝ} (hr : r ∈ Dynamics.ellipsePhaseSpace a b) :
    Dynamics.IsPlanarSymplecticAt (Dynamics.ellipseBilliardMap a b) r := by
  rw [Dynamics.isPlanarSymplecticAt_iff]
  refine ⟨(Dynamics.analyticAt_ellipseBilliardMap ha hb hr).differentiableAt, fun u v ↦ ?_⟩
  have hu : u = u.1 • (1, 0) + u.2 • (0, 1) := by ext <;> simp
  have hv : v = v.1 • (1, 0) + v.2 • (0, 1) := by ext <;> simp
  have hdet := Dynamics.det_fderiv_ellipseBilliardMap ha hb hr
  rw [TauCeti.stdSymplecticForm_apply, TauCeti.stdSymplecticForm_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  conv_lhs => rw [hu, hv, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination (u.1 * v.2 - u.2 * v.1) * hdet

/-- Every iterate `(Dynamics.ellipseBilliardMap a b)^[n]` is planar symplectic everywhere on
`Dynamics.ellipsePhaseSpace a b`. -/
theorem isPlanarSymplecticAt_iterate_ellipseBilliardMap {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (n : ℕ) {r : ℝ × ℝ} (hr : r ∈ Dynamics.ellipsePhaseSpace a b) :
    Dynamics.IsPlanarSymplecticAt ((Dynamics.ellipseBilliardMap a b)^[n]) r :=
  Dynamics.IsPlanarSymplecticAt.iterate fun k _ ↦
    isPlanarSymplecticAt_ellipseBilliardMap ha hb
      (iterate_ellipseBilliardMap_mem_ellipsePhaseSpace ha hb k hr)

/-- Every $n$-th reflected pencil curve `ellipseCausticRay a b O n` is regular everywhere. -/
theorem deriv_ellipseCausticRay_ne_zero {a b : ℝ} (hb : 0 < b) (hba : b ≤ a)
    {O : EuclideanSpace ℝ (Fin 2)} (hO : O ∈ Dynamics.ellipseInterior a b) (n : ℕ) (α : ℝ) :
    deriv (ellipseCausticRay a b O n) α ≠ 0 := by
  have ha := lt_of_lt_of_le hb hba
  have hsymp := isPlanarSymplecticAt_iterate_ellipseBilliardMap ha hb n
    (rayPencilCurve_mem_ellipsePhaseSpace hb hba hO α)
  have hd : HasDerivAt (ellipseCausticRay a b O n)
      (fderiv ℝ ((Dynamics.ellipseBilliardMap a b)^[n]) (Dynamics.rayPencilCurve O α)
        (deriv (Dynamics.rayPencilCurve O) α)) α :=
    hsymp.differentiableAt.hasFDerivAt.comp_hasDerivAt α
      (((Dynamics.contDiff_rayPencilCurve O).contDiffAt (n := 1)).differentiableAt
        one_ne_zero).hasDerivAt
  rw [hd.deriv]
  intro hz
  exact Dynamics.deriv_rayPencilCurve_ne_zero O α
    (hsymp.fderiv_bijective.injective (hz.trans (map_zero _).symm))

/-- Global real-analyticity of `Dynamics.confocalParam a b`. -/
theorem analyticAt_confocalParam (a b : ℝ) (r : ℝ × ℝ) :
    AnalyticAt ℝ (Dynamics.confocalParam a b) r := by
  have heq : Dynamics.confocalParam a b = fun u : ℝ × ℝ ↦
      a ^ 2 * Real.sin u.1 ^ 2 + b ^ 2 * Real.cos u.1 ^ 2 - u.2 ^ 2 :=
    funext (Dynamics.confocalParam_def a b)
  rw [heq]
  have h1 : AnalyticAt ℝ (fun u : ℝ × ℝ ↦ u.1) r := (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt r
  have h2 : AnalyticAt ℝ (fun u : ℝ × ℝ ↦ u.2) r := (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt r
  exact ((analyticAt_const.mul ((Real.analyticAt_sin.comp h1).pow 2)).add
    (analyticAt_const.mul ((Real.analyticAt_cos.comp h1).pow 2))).sub (h2.pow 2)

/-- Exact Fréchet derivative of `Dynamics.confocalParam a b` at $r = (\alpha, p)$:
$((a^2 - b^2)\sin(2\alpha))\,d\alpha - 2p\,dp$. -/
theorem hasFDerivAt_confocalParam (a b : ℝ) (r : ℝ × ℝ) :
    HasFDerivAt (Dynamics.confocalParam a b)
      (((a ^ 2 - b ^ 2) * Real.sin (2 * r.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ -
        (2 * r.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) r := by
  have heq : Dynamics.confocalParam a b = fun u : ℝ × ℝ ↦
      a ^ 2 * Real.sin u.1 ^ 2 + b ^ 2 * Real.cos u.1 ^ 2 - u.2 ^ 2 :=
    funext (Dynamics.confocalParam_def a b)
  rw [heq]
  have hsin : HasFDerivAt (fun u : ℝ × ℝ ↦ Real.sin u.1)
      (Real.cos r.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) r :=
    HasDerivAt.comp_hasFDerivAt r (Real.hasDerivAt_sin r.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := r))
  have hcos : HasFDerivAt (fun u : ℝ × ℝ ↦ Real.cos u.1)
      ((-Real.sin r.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) r :=
    HasDerivAt.comp_hasFDerivAt r (Real.hasDerivAt_cos r.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := r))
  have hsnd : HasFDerivAt (fun u : ℝ × ℝ ↦ u.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) r :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := r)
  have hsin2 := HasDerivAt.comp_hasFDerivAt r (hasDerivAt_pow 2 (Real.sin r.1)) hsin
  have hcos2 := HasDerivAt.comp_hasFDerivAt r (hasDerivAt_pow 2 (Real.cos r.1)) hcos
  have hsnd2 := HasDerivAt.comp_hasFDerivAt r (hasDerivAt_pow 2 r.2) hsnd
  refine (((hsin2.const_mul (a ^ 2)).add (hcos2.const_mul (b ^ 2))).sub hsnd2).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, Real.sin_two_mul]
  norm_num; ring

/-- Non-degeneracy of `Dynamics.confocalParam a b` away from the axis singularities $\lambda = a^2$
and $\lambda = b^2$. -/
theorem fderiv_confocalParam_ne_zero {a b : ℝ} {r : ℝ × ℝ}
    (ha : Dynamics.confocalParam a b r ≠ a ^ 2) (hb : Dynamics.confocalParam a b r ≠ b ^ 2) :
    fderiv ℝ (Dynamics.confocalParam a b) r ≠ 0 := by
  rw [(hasFDerivAt_confocalParam a b r).fderiv]
  intro hzero
  have h1 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L (1, 0)) hzero
  have h2 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L (0, 1)) hzero
  simp only [sub_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    zero_apply, smul_eq_mul, mul_one, mul_zero, sub_zero, zero_sub, neg_eq_zero,
    Real.sin_two_mul] at h1 h2
  have hp : r.2 = 0 := by linarith
  have hfac : (a ^ 2 - b ^ 2) * Real.sin r.1 * Real.cos r.1 = 0 := by linarith
  have hlam : Dynamics.confocalParam a b r =
      a ^ 2 * Real.sin r.1 ^ 2 + b ^ 2 * Real.cos r.1 ^ 2 := by
    rw [Dynamics.confocalParam_def, hp]; ring
  have hsc := Real.sin_sq_add_cos_sq r.1
  rcases mul_eq_zero.mp hfac with h0 | hc
  · rcases mul_eq_zero.mp h0 with hab | hs
    · exact ha (by rw [hlam, show a ^ 2 = b ^ 2 by linarith]; linear_combination b ^ 2 * hsc)
    · rw [hs] at hsc; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_add] at hsc
      exact hb (by rw [hlam, hs, hsc]; ring)
  · rw [hc] at hsc; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero] at hsc
    exact ha (by rw [hlam, hc, hsc]; ring)

/-- Discrete Arnold–Liouville translation coordinates for `Dynamics.ellipseBilliardMap a b`: on
every regular confocal leaf $\{r \in \mathcal{L}_{a, b} \mid \lambda_{a, b}(r) = \lambda_0\}$
($\lambda_0 \ne a^2, b^2$), $T_{a, b}$ acts locally in Hamiltonian-flow coordinates as translation
$t_1(T_{a, b}(r)) = t_0(r) + c$. -/
theorem prop_int_ellipseBilliard {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {r₀ : ℝ × ℝ}
    (hr₀ : r₀ ∈ Dynamics.ellipsePhaseSpace a b)
    (hfa : Dynamics.confocalParam a b r₀ ≠ a ^ 2)
    (hfb : Dynamics.confocalParam a b r₀ ≠ b ^ 2) :
    ∃ ε₀ > 0, ∃ ε₁ > 0, ∃ (γ₀ γ₁ : ℝ → ℝ × ℝ) (t₀ t₁ : ℝ × ℝ → ℝ) (c : ℝ),
      γ₀ 0 = r₀ ∧ γ₁ 0 = Dynamics.ellipseBilliardMap a b r₀ ∧
      ContDiffOn ℝ 1 γ₀ (Ioo (-ε₀) ε₀) ∧ ContDiffOn ℝ 1 γ₁ (Ioo (-ε₁) ε₁) ∧
      (∀ u ∈ Ioo (-ε₀) ε₀,
        Dynamics.confocalParam a b (γ₀ u) = Dynamics.confocalParam a b r₀ ∧
        HasDerivAt γ₀ (Dynamics.planarHamField (Dynamics.confocalParam a b) (γ₀ u)) u ∧
        deriv γ₀ u ≠ 0) ∧
      (∀ u ∈ Ioo (-ε₁) ε₁,
        Dynamics.confocalParam a b (γ₁ u) = Dynamics.confocalParam a b r₀ ∧
        HasDerivAt γ₁ (Dynamics.planarHamField (Dynamics.confocalParam a b) (γ₁ u)) u ∧
        deriv γ₁ u ≠ 0) ∧
      (∀ u ∈ Ioo (-ε₀) ε₀, t₀ (γ₀ u) = u) ∧
      (∀ u ∈ Ioo (-ε₁) ε₁, t₁ (γ₁ u) = u) ∧
      ∀ᶠ u in 𝓝 0,
        Dynamics.ellipseBilliardMap a b (γ₀ u) = γ₁ (u + c) ∧
        t₁ (Dynamics.ellipseBilliardMap a b (γ₀ u)) = t₀ (γ₀ u) + c :=
  prop_int_local_translation (Dynamics.isOpen_ellipsePhaseSpace a b)
    (fun _ hr ↦ isPlanarSymplecticAt_ellipseBilliardMap ha hb hr)
    (fun r _ ↦ (analyticAt_confocalParam a b r).contDiffAt.contDiffWithinAt)
    ((Dynamics.isOpen_ellipsePhaseSpace a b).eventually_mem hr₀ |>.mono fun _ hr ↦
      Dynamics.confocalParam_ellipseBilliardMap ha hb hr)
    hr₀ (Dynamics.mapsTo_ellipseBilliardMap ha hb hr₀) (fderiv_confocalParam_ne_zero hfa hfb)

end PhaseSpaceAndPropInt

/-! ### 2. Tangency, leaf curvature, and Cases 1 & 2 (`lemma:tang`, `lemma:inf`) -/

section ConfocalInflection

private lemma sin_sq_shift_derivs {c₀ c₁ α₀ α₁ : ℝ} (hsin : Real.sin (α₁ - α₀) = 0) :
    let g : ℝ → ℝ := fun α ↦ c₀ + c₁ * Real.sin (α - α₀) ^ 2
    g α₁ = c₀ ∧ deriv g α₁ = 0 ∧ iteratedDeriv 2 g α₁ = 2 * c₁ := by
  intro g
  have hd : ∀ α : ℝ, HasDerivAt g (c₁ * Real.sin (2 * (α - α₀))) α := fun α ↦ by
    have hsub : HasDerivAt (fun x : ℝ ↦ x - α₀) 1 α :=
      ((hasDerivAt_id α).sub_const α₀).congr_deriv (by norm_num)
    have hsq := ((hsub.sin.fun_pow 2).const_mul c₁).const_add c₀
    refine hsq.congr_deriv ?_
    rw [Real.sin_two_mul]; norm_num
  have h1 : deriv g α₁ = 0 := by
    rw [(hd α₁).deriv, Real.sin_two_mul, hsin]; ring
  have h2 : iteratedDeriv 2 g α₁ = 2 * c₁ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv g = fun α ↦ c₁ * Real.sin (2 * (α - α₀)) from funext fun α ↦ (hd α).deriv]
    have hlin : HasDerivAt (fun α : ℝ ↦ 2 * (α - α₀)) 2 α₁ :=
      (((hasDerivAt_id α₁).sub_const α₀).const_mul 2).congr_deriv (by ring)
    have hd2 := hlin.sin.const_mul c₁
    have hcos : Real.cos (2 * (α₁ - α₀)) = 1 := by
      rw [Real.cos_two_mul]; nlinarith [Real.sin_sq_add_cos_sq (α₁ - α₀), hsin]
    rw [hd2.deriv, hcos]; ring
  exact ⟨by simp [g, hsin], h1, h2⟩

private lemma leafFormDensity_confocalParam_rayPencilCurve_p {a b : ℝ}
    {O : EuclideanSpace ℝ (Fin 2)} {α₁ : ℝ}
    (hreg : fderiv ℝ (Dynamics.confocalParam a b) (Dynamics.rayPencilCurve O α₁) ≠ 0)
    (htang : deriv (Dynamics.confocalParam a b ∘ Dynamics.rayPencilCurve O) α₁ = 0) :
    let γ := Dynamics.rayPencilCurve O
    1 = Dynamics.leafFormDensity (Dynamics.confocalParam a b) γ α₁ * (2 * (γ α₁).2) ∧
      Dynamics.symplecticLeafCurvature (Dynamics.confocalParam a b) γ α₁ =
        2 * (γ α₁).2 ^ 2 * iteratedDeriv 2 (Dynamics.confocalParam a b ∘ γ) α₁ := by
  intro γ
  have hf := (analyticAt_confocalParam a b (γ α₁)).differentiableAt
  have hγ := (Dynamics.analyticAt_rayPencilCurve O α₁).differentiableAt
  have hker : fderiv ℝ (Dynamics.confocalParam a b) (γ α₁) (deriv γ α₁) = 0 := by
    rw [← (hf.hasFDerivAt.comp_hasDerivAt α₁ hγ.hasDerivAt).deriv]; exact htang
  have hX := Dynamics.planarHamField_of_hasFDerivAt (hasFDerivAt_confocalParam a b (γ α₁))
  have hscal := Dynamics.deriv_eq_leafFormDensity_smul_planarHamField_of_fderiv_eq_zero hker hreg
  have hfst : deriv γ α₁ = (1, O 0 * Real.cos α₁ + O 1 * Real.sin α₁) := by
    have h2 : HasDerivAt (fun α ↦ O 0 * Real.sin α - O 1 * Real.cos α)
        (O 0 * Real.cos α₁ + O 1 * Real.sin α₁) α₁ :=
      (((Real.hasDerivAt_sin α₁).const_mul (O 0)).fun_sub
        ((Real.hasDerivAt_cos α₁).const_mul (O 1))).congr_deriv (by ring)
    exact ((hasDerivAt_id α₁).prodMk h2).deriv
  have hρ : 1 = Dynamics.leafFormDensity (Dynamics.confocalParam a b) γ α₁ * (2 * (γ α₁).2) := by
    have hc := congrArg Prod.fst hscal
    rw [hfst, hX] at hc
    simpa only [Prod.smul_fst, smul_eq_mul, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', mul_zero, zero_sub, neg_neg, mul_one] using hc
  refine ⟨hρ, ?_⟩
  rw [Dynamics.symplecticLeafCurvature_apply]
  set ρ := Dynamics.leafFormDensity (Dynamics.confocalParam a b) γ α₁
  have hρ_ne : ρ ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hρ; norm_num at hρ
  have hsq : ρ ^ 2 * (2 * (γ α₁).2) ^ 2 = 1 := by
    calc ρ ^ 2 * (2 * (γ α₁).2) ^ 2 = (ρ * (2 * (γ α₁).2)) ^ 2 := by ring
      _ = 1 ^ 2 := by rw [← hρ]
      _ = 1 := one_pow 2
  rw [div_eq_iff (mul_ne_zero two_ne_zero (pow_ne_zero 2 hρ_ne))]
  linear_combination -iteratedDeriv 2 (Dynamics.confocalParam a b ∘ γ) α₁ * hsq

private lemma tang_step_aux {a b lam₁ lam₂ α₀ α₁ : ℝ} {O : EuclideanSpace ℝ (Fin 2)}
    (hdiag : ∀ α : ℝ, Dynamics.confocalParam a b (Dynamics.rayPencilCurve O α) =
      lam₁ + (lam₂ - lam₁) * Real.sin (α - α₀) ^ 2)
    (hsin : Real.sin (α₁ - α₀) = 0) :
    Dynamics.confocalParam a b (Dynamics.rayPencilCurve O α₁) = lam₁ ∧
      deriv (Dynamics.confocalParam a b ∘ Dynamics.rayPencilCurve O) α₁ = 0 ∧
      iteratedDeriv 2 (Dynamics.confocalParam a b ∘ Dynamics.rayPencilCurve O) α₁ =
        2 * (lam₂ - lam₁) := by
  have hfn : Dynamics.confocalParam a b ∘ Dynamics.rayPencilCurve O =
      fun α ↦ lam₁ + (lam₂ - lam₁) * Real.sin (α - α₀) ^ 2 := funext hdiag
  rw [show Dynamics.confocalParam a b (Dynamics.rayPencilCurve O α₁) =
      (Dynamics.confocalParam a b ∘ Dynamics.rayPencilCurve O) α₁ from rfl, hfn]
  exact sin_sq_shift_derivs hsin

/-- Confocal ellipse leaf tangency: at $\alpha_E$ and $\alpha_E + \pi$,
`Dynamics.rayPencilCurve O` meets the leaf $\lambda = \lambda_E(O)$ tangentially (as a global
minimum), and when $\lambda_E(O) < b^2$, its intrinsic leaf-tangency curvature equals
$4 (a^2 - \lambda_E(O)) (b^2 - \lambda_E(O))$. -/
theorem lemma_tang_ellipse {a b αE : ℝ} (hb : 0 < b) (hba : b ≤ a)
    {O : EuclideanSpace ℝ (Fin 2)}
    (hdiag : ∀ α : ℝ, Dynamics.confocalParam a b (Dynamics.rayPencilCurve O α) =
      Dynamics.confocalEllipseParam a b O +
        (Dynamics.confocalHyperbolaParam a b O - Dynamics.confocalEllipseParam a b O) *
          Real.sin (α - αE) ^ 2) :
    let lamE := Dynamics.confocalEllipseParam a b O
    (∀ α : ℝ, lamE ≤ Dynamics.confocalParam a b (Dynamics.rayPencilCurve O α)) ∧
    (∀ α₁ ∈ ({αE, αE + Real.pi} : Set ℝ),
      Dynamics.confocalParam a b (Dynamics.rayPencilCurve O α₁) = lamE ∧
      deriv (Dynamics.confocalParam a b ∘ Dynamics.rayPencilCurve O) α₁ = 0 ∧
      (lamE < b ^ 2 →
        Dynamics.symplecticLeafCurvature (Dynamics.confocalParam a b)
          (Dynamics.rayPencilCurve O) α₁ = 4 * (a ^ 2 - lamE) * (b ^ 2 - lamE))) := by
  intro lamE
  let lamH := Dynamics.confocalHyperbolaParam a b O
  have hle := Dynamics.confocalEllipseParam_le_confocalHyperbolaParam a b O
  refine ⟨fun α ↦ ?_, fun α₁ hα₁ ↦ ?_⟩
  · rw [hdiag α]; exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hle) (sq_nonneg _))
  · have hsin : Real.sin (α₁ - αE) = 0 := by
      rcases hα₁ with rfl | rfl <;> simp [sub_self, add_sub_cancel_left]
    obtain ⟨hl, hd, hd2⟩ := tang_step_aux hdiag hsin
    refine ⟨hl, hd, fun hElt ↦ ?_⟩
    have hdiag₁ : ∀ α : ℝ, Dynamics.confocalParam a b (α, O 0 * Real.sin α - O 1 * Real.cos α) =
        lamE + (lamH - lamE) * Real.sin (α - α₁) ^ 2 := fun α ↦ by
      change Dynamics.confocalParam a b (Dynamics.rayPencilCurve O α) = _; rw [hdiag]
      rcases hα₁ with rfl | rfl
      · rfl
      · rw [show α - (αE + Real.pi) = (α - αE) - Real.pi by ring, Real.sin_sub_pi, neg_sq]
    obtain ⟨_, hcurv, _, _⟩ := Dynamics.confocal_tangency_curvature_ellipse hb hba hElt hdiag₁
    have hreg := fderiv_confocalParam_ne_zero (r := Dynamics.rayPencilCurve O α₁)
      (by rw [hl]; exact (by nlinarith : lamE < a ^ 2).ne) (by rw [hl]; exact hElt.ne)
    rw [(leafFormDensity_confocalParam_rayPencilCurve_p hreg hd).2, hd2]
    change 2 * (O 0 * Real.sin α₁ - O 1 * Real.cos α₁) ^ 2 * (2 * (lamH - lamE)) = _
    linear_combination 4 * hcurv

/-- Confocal hyperbola leaf tangency: at $\alpha_H = \alpha_E + \pi / 2$ and $\alpha_H + \pi$,
`Dynamics.rayPencilCurve O` meets the leaf $\lambda = \lambda_H(O)$ tangentially (as a global
maximum), and when $b^2 < \lambda_H(O) < a^2$, its intrinsic leaf-tangency curvature equals
$4 (a^2 - \lambda_H(O)) (b^2 - \lambda_H(O))$. -/
theorem lemma_tang_hyperbola {a b αE : ℝ} {O : EuclideanSpace ℝ (Fin 2)}
    (hdiag : ∀ α : ℝ, Dynamics.confocalParam a b (Dynamics.rayPencilCurve O α) =
      Dynamics.confocalEllipseParam a b O +
        (Dynamics.confocalHyperbolaParam a b O - Dynamics.confocalEllipseParam a b O) *
          Real.sin (α - αE) ^ 2) :
    let lamH := Dynamics.confocalHyperbolaParam a b O
    let αH := αE + Real.pi / 2
    (∀ α : ℝ, Dynamics.confocalParam a b (Dynamics.rayPencilCurve O α) ≤ lamH) ∧
    (∀ α₁ ∈ ({αH, αH + Real.pi} : Set ℝ),
      Dynamics.confocalParam a b (Dynamics.rayPencilCurve O α₁) = lamH ∧
      deriv (Dynamics.confocalParam a b ∘ Dynamics.rayPencilCurve O) α₁ = 0 ∧
      (b ^ 2 < lamH → lamH < a ^ 2 →
        Dynamics.symplecticLeafCurvature (Dynamics.confocalParam a b)
          (Dynamics.rayPencilCurve O) α₁ = 4 * (a ^ 2 - lamH) * (b ^ 2 - lamH))) := by
  intro lamH αH
  let lamE := Dynamics.confocalEllipseParam a b O
  have hle := Dynamics.confocalEllipseParam_le_confocalHyperbolaParam a b O
  have hdiagH : ∀ α : ℝ, Dynamics.confocalParam a b (Dynamics.rayPencilCurve O α) =
      lamH + (lamE - lamH) * Real.sin (α - αH) ^ 2 := fun α ↦ by
    have h := Dynamics.confocalParam_pencil_diag_hyperbola hdiag α
    change Dynamics.confocalParam a b (Dynamics.rayPencilCurve O α) = _ at h
    rw [h]; ring
  refine ⟨fun α ↦ ?_, fun α₁ hα₁ ↦ ?_⟩
  · rw [hdiagH α]; linarith [mul_nonneg (sub_nonneg.mpr hle) (sq_nonneg (Real.sin (α - αH)))]
  · have hsin : Real.sin (α₁ - αH) = 0 := by
      rcases hα₁ with rfl | rfl <;> simp [sub_self, add_sub_cancel_left]
    obtain ⟨hl, hd, hd2⟩ := tang_step_aux hdiagH hsin
    refine ⟨hl, hd, fun hblt hHlt ↦ ?_⟩
    have hdiag₀ : ∀ α : ℝ, Dynamics.confocalParam a b (α, O 0 * Real.sin α - O 1 * Real.cos α) =
        lamE + (lamH - lamE) * Real.sin (α - (α₁ - Real.pi / 2)) ^ 2 := fun α ↦ by
      change Dynamics.confocalParam a b (Dynamics.rayPencilCurve O α) = _; rw [hdiag]
      dsimp only [lamE, lamH]
      rcases hα₁ with rfl | rfl
      · simp [αH]
      · rw [show α - (αH + Real.pi - Real.pi / 2) = (α - αE) - Real.pi by ring,
          Real.sin_sub_pi, neg_sq]
    obtain ⟨_, hcurv, _, _⟩ := Dynamics.confocal_tangency_curvature_hyperbola hblt hHlt hdiag₀
    have hα₁' : α₁ - Real.pi / 2 + Real.pi / 2 = α₁ := sub_add_cancel α₁ (Real.pi / 2)
    rw [hα₁'] at hcurv
    have hreg := fderiv_confocalParam_ne_zero (r := Dynamics.rayPencilCurve O α₁)
      (by rw [hl]; exact hHlt.ne) (by rw [hl]; exact hblt.ne')
    rw [(leafFormDensity_confocalParam_rayPencilCurve_p hreg hd).2, hd2]
    change 2 * (O 0 * Real.sin α₁ - O 1 * Real.cos α₁) ^ 2 * (2 * (lamE - lamH)) = _
    linear_combination 4 * hcurv

/-- For any point $r_0$ on a non-singular confocal leaf $\lambda_{a, b}(r_0) = \lambda_1$
($\lambda_1 \ne a^2, b^2$), there exists a local leaf-tangent inflection reference curve
$\gamma_{\mathrm{ref}}$ (an affine ray pencil if $r_{0,2} \ne 0$, or a vertical parallel pencil
if $r_{0,2} = 0$) matching `confocalTangencyProj a b lam₁ r₀` and carrying exact intrinsic curvature
$4(a^2 - \lambda_1)(b^2 - \lambda_1)$. -/
theorem exists_leafTangent_reference_of_confocalParam {a b lam₁ : ℝ} {r₀ : ℝ × ℝ}
    (ha : lam₁ ≠ a ^ 2) (hb : lam₁ ≠ b ^ 2)
    (hlam : Dynamics.confocalParam a b r₀ = lam₁) :
    ∃ (γ_ref : ℝ → ℝ × ℝ) (s_ref c : ℝ), c ≠ 0 ∧
      ContDiffAt ℝ 2 γ_ref s_ref ∧ γ_ref s_ref = r₀ ∧ deriv γ_ref s_ref ≠ 0 ∧
      deriv (Dynamics.confocalParam a b ∘ γ_ref) s_ref = 0 ∧
      Dynamics.symplecticLeafCurvature (Dynamics.confocalParam a b) γ_ref s_ref =
        4 * (a ^ 2 - lam₁) * (b ^ 2 - lam₁) ∧
      Dynamics.IsInflectionPoint γ_ref s_ref ∧
      Dynamics.confocalTangencyProj a b lam₁ r₀ = c • Dynamics.causticProj γ_ref s_ref := by
  have hreg := fderiv_confocalParam_ne_zero (a := a) (b := b) (r := r₀)
    (by rw [hlam]; exact ha) (by rw [hlam]; exact hb)
  by_cases hp : r₀.2 ≠ 0
  · let O₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2
      ![(a ^ 2 - lam₁) * Real.sin r₀.1 / r₀.2, -(b ^ 2 - lam₁) * Real.cos r₀.1 / r₀.2]
    have hO₁0 : O₁ 0 = (a ^ 2 - lam₁) * Real.sin r₀.1 / r₀.2 := rfl
    have hO₁1 : O₁ 1 = -(b ^ 2 - lam₁) * Real.cos r₀.1 / r₀.2 := rfl
    have hsc := Real.sin_sq_add_cos_sq r₀.1
    have hlam' : a ^ 2 * Real.sin r₀.1 ^ 2 + b ^ 2 * Real.cos r₀.1 ^ 2 - r₀.2 ^ 2 = lam₁ := by
      simpa [Dynamics.confocalParam_def] using hlam
    have hpt : Dynamics.rayPencilCurve O₁ r₀.1 = r₀ := Prod.ext rfl <| by
      rw [Dynamics.rayPencilCurve_snd, hO₁0, hO₁1]; field_simp [hp]; linear_combination hlam' -
        lam₁ * hsc
    let lam₂ := lam₁ + (a ^ 2 - lam₁) * (b ^ 2 - lam₁) / r₀.2 ^ 2
    have hdiag : ∀ α : ℝ, Dynamics.confocalParam a b (Dynamics.rayPencilCurve O₁ α) =
        lam₁ + (lam₂ - lam₁) * Real.sin (α - r₀.1) ^ 2 := fun α ↦ by
      change Dynamics.confocalParam a b (α, O₁ 0 * Real.sin α - O₁ 1 * Real.cos α) = _
      rw [Dynamics.confocalParam_pencil, Real.sin_sub, hO₁0, hO₁1]
      dsimp only [lam₂]; rw [add_sub_cancel_left]; field_simp [hp]
      linear_combination -(a ^ 2 - lam₁) * Real.sin α ^ 2 * (hlam' - lam₁ * hsc) -
        (b ^ 2 - lam₁) * Real.cos α ^ 2 * (hlam' - lam₁ * hsc) +
        r₀.2 ^ 2 * lam₁ * Real.sin_sq_add_cos_sq α
    obtain ⟨_, hd, hd2⟩ := tang_step_aux (α₁ := r₀.1) hdiag (by simp [sub_self, Real.sin_zero])
    have hcurv := (leafFormDensity_confocalParam_rayPencilCurve_p (O := O₁) (α₁ := r₀.1)
      (by rw [hpt]; exact hreg) hd).2
    rw [hpt, hd2] at hcurv
    refine ⟨Dynamics.rayPencilCurve O₁, r₀.1, r₀.2, hp,
      (Dynamics.contDiff_rayPencilCurve O₁).contDiffAt, hpt,
      Dynamics.deriv_rayPencilCurve_ne_zero O₁ r₀.1, hd, ?_,
      Dynamics.isInflectionPoint_rayPencilCurve O₁ r₀.1, ?_⟩
    · rw [hcurv]; dsimp only [lam₂]; field_simp [hp]; ring
    · have hfst1 : deriv (Prod.fst ∘ Dynamics.rayPencilCurve O₁) r₀.1 = 1 := deriv_id r₀.1
      have hc_eq : Dynamics.causticProj (Dynamics.rayPencilCurve O₁) r₀.1 =
          EuclideanGeometry.affineToProj O₁ := by
        rw [Dynamics.causticProj_eq_smul_affineToProj (by rw [hfst1]; exact one_ne_zero), hfst1,
          one_smul, Dynamics.causticAffine_rayPencilCurve]
      rw [hc_eq]
      ext i; fin_cases i
      · simp [Pi.smul_apply, smul_eq_mul, Dynamics.confocalTangencyProj_zero,
          EuclideanGeometry.affineToProj_zero, hO₁0, mul_div_cancel₀ _ hp]
      · simp [Pi.smul_apply, smul_eq_mul, Dynamics.confocalTangencyProj_one,
          EuclideanGeometry.affineToProj_one, hO₁1, mul_div_cancel₀ _ hp]
      · simp [Pi.smul_apply, smul_eq_mul, Dynamics.confocalTangencyProj_two,
          EuclideanGeometry.affineToProj_two]
  · push Not at hp
    let γ_ref := Dynamics.verticalPencilCurve r₀.1
    let c := (a ^ 2 - b ^ 2) * Real.sin r₀.1 * Real.cos r₀.1
    have hlam' : a ^ 2 * Real.sin r₀.1 ^ 2 + b ^ 2 * Real.cos r₀.1 ^ 2 = lam₁ := by
      have := hlam; rw [Dynamics.confocalParam_def, hp] at this; linarith
    have hsc := Real.sin_sq_add_cos_sq r₀.1
    have hc_ne : c ≠ 0 := fun hc0 ↦ by
      rcases mul_eq_zero.mp hc0 with h0 | hcos
      · rcases mul_eq_zero.mp h0 with hab | hsin
        · exact ha (by linear_combination -hlam' + a ^ 2 * hsc - Real.cos r₀.1 ^ 2 * hab)
        · simp only [hsin, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
            zero_add] at hlam' hsc
          exact hb (by rw [← hlam', hsc, mul_one])
      · simp only [hcos, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          add_zero] at hlam' hsc
        exact ha (by rw [← hlam', hsc, mul_one])
    have hpt : γ_ref 0 = r₀ := Prod.ext rfl hp.symm
    have hfn : Dynamics.confocalParam a b ∘ γ_ref = fun s : ℝ ↦ lam₁ - s ^ 2 := funext fun s ↦ by
      simp only [Function.comp_apply, γ_ref, Dynamics.verticalPencilCurve_def,
        Dynamics.confocalParam_apply, hlam']
    have hd : deriv (Dynamics.confocalParam a b ∘ γ_ref) 0 = 0 := by
      rw [hfn, ((hasDerivAt_const (0 : ℝ) lam₁).fun_sub (hasDerivAt_pow 2 0)).deriv]; norm_num
    have hd2 : iteratedDeriv 2 (Dynamics.confocalParam a b ∘ γ_ref) 0 = -2 := by
      rw [hfn, iteratedDeriv_succ, iteratedDeriv_one]
      have hd1 : deriv (fun s : ℝ ↦ lam₁ - s ^ 2) = fun s ↦ -2 * s := funext fun s ↦ by
        rw [((hasDerivAt_const s lam₁).fun_sub (hasDerivAt_pow 2 s)).deriv]; norm_num
      have hd2' : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-2)
      rw [hd1, hd2'.deriv]
    have hX := Dynamics.planarHamField_of_hasFDerivAt (hasFDerivAt_confocalParam a b (γ_ref 0))
    have hf := (analyticAt_confocalParam a b (γ_ref 0)).differentiableAt
    have hγd : DifferentiableAt ℝ γ_ref 0 :=
      ((Dynamics.contDiff_verticalPencilCurve r₀.1).contDiffAt (n := 1)).differentiableAt
        one_ne_zero
    have hker : fderiv ℝ (Dynamics.confocalParam a b) (γ_ref 0) (deriv γ_ref 0) = 0 := by
      rw [← (hf.hasFDerivAt.comp_hasDerivAt 0 hγd.hasDerivAt).deriv]; exact hd
    have hscal := Dynamics.deriv_eq_leafFormDensity_smul_planarHamField_of_fderiv_eq_zero
      hker (hpt ▸ hreg)
    have hγ' : deriv γ_ref 0 = (0, 1) :=
      ((hasDerivAt_const (0 : ℝ) r₀.1).prodMk (hasDerivAt_id 0)).deriv
    set ρ := Dynamics.leafFormDensity (Dynamics.confocalParam a b) γ_ref 0
    have hρ : 1 = ρ * (2 * c) := by
      have hs := congrArg Prod.snd hscal
      rw [hγ', hX] at hs
      simp only [Prod.smul_snd, smul_eq_mul, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', mul_one, mul_zero, sub_zero, γ_ref,
        Dynamics.verticalPencilCurve_fst, Real.sin_two_mul] at hs
      dsimp [c]; linarith
    have hcurv : Dynamics.symplecticLeafCurvature (Dynamics.confocalParam a b) γ_ref 0 =
        4 * (a ^ 2 - lam₁) * (b ^ 2 - lam₁) := by
      rw [Dynamics.symplecticLeafCurvature_apply, hd2]
      have hρ_ne : ρ ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hρ; norm_num at hρ
      have hsq : ρ ^ 2 * (2 * c) ^ 2 = 1 := by
        calc ρ ^ 2 * (2 * c) ^ 2 = (ρ * (2 * c)) ^ 2 := by ring
          _ = 1 ^ 2 := by rw [← hρ]
          _ = 1 := one_pow 2
      have hcurv_eq : -2 / (2 * ρ ^ 2) = -4 * c ^ 2 := by
        rw [div_eq_iff (mul_ne_zero two_ne_zero (pow_ne_zero 2 hρ_ne))]
        linear_combination 2 * hsq
      rw [hcurv_eq]; dsimp [c]
      have ha1 : a ^ 2 - lam₁ = (a ^ 2 - b ^ 2) * Real.cos r₀.1 ^ 2 := by
        linear_combination hlam' - a ^ 2 * hsc
      have hb1 : b ^ 2 - lam₁ = -(a ^ 2 - b ^ 2) * Real.sin r₀.1 ^ 2 := by
        linear_combination hlam' - b ^ 2 * hsc
      rw [ha1, hb1]; ring
    have hinf : Dynamics.IsInflectionPoint γ_ref 0 :=
      (Dynamics.isInflectionPoint_iff_rayCurveWronskian_eq_zero
        (Dynamics.contDiff_verticalPencilCurve r₀.1).contDiffAt
        (Dynamics.deriv_verticalPencilCurve_ne_zero r₀.1 0)).mpr
        (Dynamics.rayCurveWronskian_verticalPencilCurve r₀.1 0)
    refine ⟨γ_ref, 0, c, hc_ne, (Dynamics.contDiff_verticalPencilCurve r₀.1).contDiffAt, hpt,
      Dynamics.deriv_verticalPencilCurve_ne_zero r₀.1 0, hd, hcurv, hinf, ?_⟩
    have hf1 : deriv (Prod.fst ∘ γ_ref) 0 = 0 := deriv_const 0 r₀.1
    have hf2 : deriv (Prod.snd ∘ γ_ref) 0 = 1 := deriv_id 0
    have hca : Dynamics.causticProj γ_ref 0 = ![Real.cos r₀.1, Real.sin r₀.1, 0] := by
      ext i; fin_cases i <;>
        simp [Dynamics.causticProj_zero, Dynamics.causticProj_one, Dynamics.causticProj_two,
          hf1, hf2, γ_ref]
    rw [hca]
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Dynamics.confocalTangencyProj_zero,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, c]
      linear_combination Real.sin r₀.1 * hlam' - a ^ 2 * Real.sin r₀.1 * hsc
    · simp only [Fin.mk_one, Fin.isValue, Dynamics.confocalTangencyProj_one,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero, c]
      linear_combination -Real.cos r₀.1 * hlam' + b ^ 2 * Real.cos r₀.1 * hsc
    · simp [Dynamics.confocalTangencyProj_two, hp]

/-- One-step inflection transfer across a non-singular confocal leaf: any regular $C^2$ curve
$\gamma$ tangent to a non-singular confocal leaf $\lambda_{a, b} = \lambda_1$
($\lambda_1 \ne a^2, b^2$) with intrinsic curvature $4 (a^2 - \lambda_1) (b^2 - \lambda_1)$ at
$s_0$ maps under $T_{a, b}$ to a leaf-tangent curve with matching 2-jet to a pencil reference curve
and hence an inflection point at $T_{a, b}(\gamma s_0)$. -/
theorem lemma_inf_step {a b lam₁ : ℝ} (ha : 0 < a) (hb : 0 < b) (ha_ne : lam₁ ≠ a ^ 2)
    (hb_ne : lam₁ ≠ b ^ 2) {γ : ℝ → ℝ × ℝ} {s₀ : ℝ}
    (hγ : ContDiffAt ℝ 2 γ s₀) (hγ' : deriv γ s₀ ≠ 0)
    (hmem : γ s₀ ∈ Dynamics.ellipsePhaseSpace a b)
    (hlam : Dynamics.confocalParam a b (γ s₀) = lam₁)
    (htang : deriv (Dynamics.confocalParam a b ∘ γ) s₀ = 0)
    (hcurv : Dynamics.symplecticLeafCurvature (Dynamics.confocalParam a b) γ s₀ =
      4 * (a ^ 2 - lam₁) * (b ^ 2 - lam₁)) :
    let T := Dynamics.ellipseBilliardMap a b
    Dynamics.confocalParam a b ((T ∘ γ) s₀) = lam₁ ∧
      deriv (Dynamics.confocalParam a b ∘ (T ∘ γ)) s₀ = 0 ∧
      deriv (T ∘ γ) s₀ ≠ 0 ∧
      Dynamics.symplecticLeafCurvature (Dynamics.confocalParam a b) (T ∘ γ) s₀ =
        4 * (a ^ 2 - lam₁) * (b ^ 2 - lam₁) ∧
      Dynamics.IsInflectionPoint (T ∘ γ) s₀ := by
  intro T
  have hf_diff := (analyticAt_confocalParam a b (T (γ s₀))).differentiableAt
  have hinv : Dynamics.confocalParam a b ∘ T =ᶠ[𝓝 (γ s₀)] Dynamics.confocalParam a b :=
    (Dynamics.isOpen_ellipsePhaseSpace a b).eventually_mem hmem |>.mono fun _ hr ↦
      Dynamics.confocalParam_ellipseBilliardMap ha hb hr
  have hreg := fderiv_confocalParam_ne_zero (a := a) (b := b) (r := γ s₀)
    (by rw [hlam]; exact ha_ne) (by rw [hlam]; exact hb_ne)
  obtain ⟨htang', hγ1', hcurv'⟩ := Dynamics.symplecticLeafCurvature_comp_symplectic
    (isPlanarSymplecticAt_ellipseBilliardMap ha hb hmem) hf_diff hinv hreg
    (hγ.differentiableAt (by norm_num)) htang hγ'
  have hlam' : Dynamics.confocalParam a b ((T ∘ γ) s₀) = lam₁ := by
    change Dynamics.confocalParam a b (T (γ s₀)) = lam₁
    rw [Dynamics.confocalParam_ellipseBilliardMap ha hb hmem, hlam]
  obtain ⟨γ_ref, s_ref, _, _, hγ_ref_cd, hpt, hγ_ref', htang_ref, hcurv_ref, hinf_ref, _⟩ :=
    exists_leafTangent_reference_of_confocalParam ha_ne hb_ne hlam'
  have hreg' := fderiv_confocalParam_ne_zero (a := a) (b := b) (r := (T ∘ γ) s₀)
    (by rw [hlam']; exact ha_ne) (by rw [hlam']; exact hb_ne)
  have hTγ_cd : ContDiffAt ℝ 2 (T ∘ γ) s₀ :=
    (Dynamics.analyticAt_ellipseBilliardMap ha hb hmem).contDiffAt.comp s₀ hγ
  obtain ⟨_, hmatch⟩ := Dynamics.exists_hasMatchingTwoJetVia_of_symplecticLeafCurvature_eq
    (analyticAt_confocalParam a b ((T ∘ γ) s₀)).contDiffAt hreg' hTγ_cd hγ_ref_cd rfl hpt
    htang' htang_ref hγ1' hγ_ref' (by rw [hcurv', hcurv, hcurv_ref])
  exact ⟨hlam', htang', hγ1', hcurv'.trans hcurv,
    Dynamics.isInflectionPoint_of_hasMatchingTwoJetVia hTγ_cd hγ_ref_cd hmatch hinf_ref⟩

/-- Non-singular confocal leaf inflection theorem for all $n \in \mathbb{N}$: at any ray
$\alpha_1$ along which `Dynamics.rayPencilCurve O` is tangent to a non-singular confocal leaf
$\lambda_{a, b} = \lambda_1$ ($\lambda_1 \ne a^2, b^2$) with intrinsic curvature
$4 (a^2 - \lambda_1)(b^2 - \lambda_1)$, every iterate `ellipseCausticRay a b O n` has an
inflection point at $\alpha_1$, with projective caustic point lying on the conic
`Dynamics.confocalConicMatrix a b lam₁` as a nonzero multiple of
`Dynamics.confocalTangencyProj a b lam₁ (ellipseCausticRay a b O n α₁)`. -/
theorem case_one_two_confocal_inflection {a b lam₁ : ℝ} (hb : 0 < b) (hba : b ≤ a)
    (ha_ne : lam₁ ≠ a ^ 2) (hb_ne : lam₁ ≠ b ^ 2) {O : EuclideanSpace ℝ (Fin 2)}
    (hO : O ∈ Dynamics.ellipseInterior a b) {α₁ : ℝ} (n : ℕ)
    (hlam : Dynamics.confocalParam a b (Dynamics.rayPencilCurve O α₁) = lam₁)
    (htang : deriv (Dynamics.confocalParam a b ∘ Dynamics.rayPencilCurve O) α₁ = 0)
    (hcurv : Dynamics.symplecticLeafCurvature (Dynamics.confocalParam a b)
      (Dynamics.rayPencilCurve O) α₁ = 4 * (a ^ 2 - lam₁) * (b ^ 2 - lam₁)) :
    let rₙ := ellipseCausticRay a b O n α₁
    Dynamics.IsInflectionPoint (ellipseCausticRay a b O n) α₁ ∧
      Dynamics.confocalParam a b rₙ = lam₁ ∧
      EuclideanGeometry.IsOnConic (Dynamics.confocalConicMatrix a b lam₁)
        (Dynamics.causticProj (ellipseCausticRay a b O n) α₁) ∧
      ∃ k : ℝ, k ≠ 0 ∧
        Dynamics.causticProj (ellipseCausticRay a b O n) α₁ =
          k • Dynamics.confocalTangencyProj a b lam₁ rₙ := by
  intro rₙ
  have ha := lt_of_lt_of_le hb hba
  have hmem := rayPencilCurve_mem_ellipsePhaseSpace hb hba hO α₁
  have hsymp := isPlanarSymplecticAt_iterate_ellipseBilliardMap ha hb n hmem
  have hf_diff := (analyticAt_confocalParam a b rₙ).differentiableAt
  have hinv : Dynamics.confocalParam a b ∘ (Dynamics.ellipseBilliardMap a b)^[n] =ᶠ[𝓝
      (Dynamics.rayPencilCurve O α₁)] Dynamics.confocalParam a b :=
    (Dynamics.isOpen_ellipsePhaseSpace a b).eventually_mem hmem |>.mono fun _ hr ↦
      confocalParam_iterate_ellipseBilliardMap ha hb n hr
  have hreg := fderiv_confocalParam_ne_zero (a := a) (b := b) (r := Dynamics.rayPencilCurve O α₁)
    (by rw [hlam]; exact ha_ne) (by rw [hlam]; exact hb_ne)
  obtain ⟨htang_n, hγn', hcurv_n⟩ := Dynamics.symplecticLeafCurvature_comp_symplectic hsymp
    hf_diff hinv hreg ((Dynamics.analyticAt_rayPencilCurve O α₁).differentiableAt) htang
    (Dynamics.deriv_rayPencilCurve_ne_zero O α₁)
  change Dynamics.symplecticLeafCurvature (Dynamics.confocalParam a b)
    (ellipseCausticRay a b O n) α₁ = _ at hcurv_n
  change deriv (Dynamics.confocalParam a b ∘ ellipseCausticRay a b O n) α₁ = 0 at htang_n
  change deriv (ellipseCausticRay a b O n) α₁ ≠ 0 at hγn'
  have hlam_n : Dynamics.confocalParam a b rₙ = lam₁ := by
    dsimp only [rₙ]; rw [confocalParam_ellipseCausticRay hb hba hO n α₁, hlam]
  obtain ⟨γ_ref, s_ref, c, hc_ne, hγ_ref_cd, hpt, hγ_ref', htang_ref, hcurv_ref, hinf_ref,
      hproj_ref⟩ := exists_leafTangent_reference_of_confocalParam ha_ne hb_ne hlam_n
  have hreg_n := fderiv_confocalParam_ne_zero (a := a) (b := b) (r := rₙ)
    (by rw [hlam_n]; exact ha_ne) (by rw [hlam_n]; exact hb_ne)
  have hγn_cd : ContDiffAt ℝ 2 (ellipseCausticRay a b O n) α₁ :=
    (analyticAt_ellipseCausticRay hb hba hO n α₁).contDiffAt
  obtain ⟨ψ, hmatch⟩ := Dynamics.exists_hasMatchingTwoJetVia_of_symplecticLeafCurvature_eq
    (analyticAt_confocalParam a b rₙ).contDiffAt hreg_n hγn_cd hγ_ref_cd rfl hpt htang_n htang_ref
    hγn' hγ_ref' (by rw [hcurv_n, hcurv, hcurv_ref])
  have hinf_n := Dynamics.isInflectionPoint_of_hasMatchingTwoJetVia hγn_cd hγ_ref_cd hmatch hinf_ref
  obtain ⟨hψ_cd, hψ0, hψ', h0, h1, _⟩ :=
    (Dynamics.hasMatchingTwoJetVia_iff_iteratedDeriv_eq hγn_cd hγ_ref_cd).mp hmatch
  have hγ_ref_d := (hψ0.symm ▸ hγ_ref_cd).differentiableAt (by norm_num)
  have hderiv_rel : deriv (ellipseCausticRay a b O n) α₁ = deriv ψ α₁ • deriv γ_ref s_ref := by
    rw [h1, (hγ_ref_d.hasDerivAt.scomp α₁ (hψ_cd.differentiableAt (by norm_num)).hasDerivAt).deriv,
      hψ0]
  have hproj_ref' : Dynamics.causticProj γ_ref s_ref =
      c⁻¹ • Dynamics.confocalTangencyProj a b lam₁ rₙ := (eq_inv_smul_iff₀ hc_ne).mpr hproj_ref.symm
  have hproj_n : Dynamics.causticProj (ellipseCausticRay a b O n) α₁ =
      (deriv ψ α₁ * c⁻¹) • Dynamics.confocalTangencyProj a b lam₁ rₙ := by
    rw [Dynamics.causticProj_eq_smul_of_matchingOneJet
        (hγn_cd.differentiableAt (by norm_num)) (hγ_ref_cd.differentiableAt (by norm_num))
        h0 hderiv_rel, hproj_ref', smul_smul]
  refine ⟨hinf_n, hlam_n, ?_, deriv ψ α₁ * c⁻¹, mul_ne_zero hψ' (inv_ne_zero hc_ne), hproj_n⟩
  rw [hproj_n]
  exact EuclideanGeometry.isOnConic_smul _
    (Dynamics.isOnConic_confocalConicMatrix_confocalTangencyProj hlam_n)

end ConfocalInflection

end Papers.arxiv_2406_11074
