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
public import PaperLib.Dynamics.Billiard.OrdinaryCusp
public import PaperLib.Dynamics.Billiard.OrientedLineCaustic
public import Papers.arxiv_2406_11074.CircleTwistAlgebra

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases

/-!
# Exact Four Ordinary Cusps for Circular Billiard Caustics (Theorem 2)

Formalization of Section 4 and Theorem 2 of
Bor–Spivakovsky–Tabachnikov, *Cusps of caustics by reflection in ellipses*
(`main.tex`): for any non-central interior point $O$ of a circular
billiard table $C$ of radius $R > 0$ and every $n \ge 1$, the $n$-th caustic by reflection from $O$
has exactly four cusps (parametrized by four pairwise distinct ray angles modulo $2\pi$, with
pairwise distinct reflected rays in phase space), two lying on the line through $O$ and the center
(possibly at infinity in $\mathbb{RP}^2$ when $2 n \|O\| = R$), two lying on the circle through $O$
concentric with $C$, and all four are ordinary cusps.

## Main declarations

* `Papers.arxiv_2406_11074.lemma_pencil_rayPencilCurve`,
  `Papers.arxiv_2406_11074.lemma_pencil_polar`: Section 4.1 Lemma (`\label{lemma:pencil}` /
  `\label{eq:line}`) in Cartesian and polar coordinates.
* `Papers.arxiv_2406_11074.lemma_inf3_twistMap`: Section 4.1 Lemma (`\label{lemma:inf3}` /
  `\label{eq:finf}`) characterizing twist-map inflections uniformly across vertical tangents.
* `Papers.arxiv_2406_11074.circleCausticRay`,
  `Papers.arxiv_2406_11074.iterate_ellipseBilliardMap_circle`,
  `Papers.arxiv_2406_11074.analyticAt_circleCausticRay`,
  `Papers.arxiv_2406_11074.deriv_circleCausticRay_ne_zero`: exact iterated reflection formula,
  real-analyticity, and everywhere regularity of the $n$-th reflected pencil curve.
* `Papers.arxiv_2406_11074.isInflectionPoint_circleCausticRay_iff`,
  `Papers.arxiv_2406_11074.isOrdinaryInflectionPoint_circleCausticRay_iff`,
  `Papers.arxiv_2406_11074.isProjectiveOrdinaryCuspAt_circleCaustic_iff`: exact iff
  characterizations showing inflection points and projective ordinary cusps occur precisely at
  the four distinct angles $\theta, \theta + \pi, \theta + \pi/2, \theta - \pi/2 \pmod{2\pi}$.
* `Papers.arxiv_2406_11074.circleCaustic_cusp_locations`,
  `Papers.arxiv_2406_11074.theorem_two_circle_caustic_cusps`: Section 1 / Section 4 Theorem 2 for
  an arbitrary circle of radius $R > 0$, including exact affine ordinary
  cusps when finite and projective ordinary cusps at infinity.

## Source correspondence

Corresponds to `main.tex`:
* `\label{lemma:pencil}`, `\label{eq:line}`: `lemma_pencil_rayPencilCurve`, `lemma_pencil_polar`.
* `\label{lemma:inf3}`, `\label{eq:finf}`: `lemma_inf3_twistMap`.
* Section 4.2:
  `isInflectionPoint_circleCausticRay_iff`, `circleCuspAngles_pairwise_ne`,
  `circleCuspReflectedRays_pairwise_ne`.
* Section 4.3 & Theorem 2: `isOrdinaryInflectionPoint_circleCausticRay_iff`,
  `isProjectiveOrdinaryCuspAt_circleCaustic_iff`, `circleCaustic_cusp_locations`,
  `theorem_two_circle_caustic_cusps`.

## Formalization Notes

In `main.tex` Section 4.3 (line 771), the prose writes
$p = a\cos\alpha$ for $O = (a, 0)$, whereas `\eqref{eq:line}` and the 3-jet formulas at
$(0, 0)$ and $(\pi/2, a)$ use $p = a\sin\alpha$ (`pencilSupport a 0 α = a * Real.sin α`).
-/

@[expose] public section

open Filter Set
open scoped ContDiff RealInnerProductSpace Topology

namespace Papers.arxiv_2406_11074

/-! ### 1. Pencil support, twist-map inflection lemma, and vertical scaling -/

section PencilAndScaling

/-- The pencil of oriented rays through $O = (O_0, O_1) \in \mathbb{R}^2$ is given by
$p(\alpha) = O_0 \sin\alpha - O_1 \cos\alpha$, and every ray on `Dynamics.rayPencilCurve O`
is incident to $O$. -/
theorem lemma_pencil_rayPencilCurve (O : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    Dynamics.rayPencilCurve O α = (α, O 0 * Real.sin α - O 1 * Real.cos α) ∧
      (Dynamics.rayPencilCurve O α).2 = pencilSupport (O 0) (O 1) α ∧
      Dynamics.IsIncidentToRay (Dynamics.rayPencilCurve O α) O :=
  ⟨rfl, rfl, Dynamics.isIncidentToRay_rayPencilCurve O α⟩

/-- Polar pencil equation: writing $O = r (\cos\theta, \sin\theta)$, the signed distance of the
ray of direction $\alpha$ through $O$ is $r \sin(\alpha - \theta)$. -/
theorem lemma_pencil_polar (r θ α : ℝ) :
    (Dynamics.rayPencilCurve (WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]) α).2 =
      r * Real.sin (α - θ) :=
  Dynamics.rayPencilCurve_polar r θ α

/-- Twist-map inflection criterion: for $C^2$ functions $p$ at $\alpha_0$ and $\varphi$ at
$p(\alpha_0)$, the image of the graph of $p$ under $(\alpha, p) \mapsto (\alpha + \varphi(p), p)$
has an inflection point at $\alpha_0$ iff
$p''(\alpha_0) + p(\alpha_0)(1 + p'(\alpha_0)\varphi'(p(\alpha_0)))^3 =
  p'(\alpha_0)^3 \varphi''(p(\alpha_0))$. -/
theorem lemma_inf3_twistMap {p φ : ℝ → ℝ} {α₀ : ℝ}
    (hp : ContDiffAt ℝ 2 p α₀) (hφ : ContDiffAt ℝ 2 φ (p α₀)) :
    Dynamics.IsInflectionPoint (fun α ↦ (α + φ (p α), p α)) α₀ ↔
      iteratedDeriv 2 p α₀ + p α₀ * (1 + deriv p α₀ * deriv φ (p α₀)) ^ 3 =
        (deriv p α₀) ^ 3 * iteratedDeriv 2 φ (p α₀) :=
  Dynamics.isInflectionPoint_twistMap_iff hp hφ

/-- Polar representation of any nonzero point $O \in \mathbb{R}^2$ with radius $r = \|O\| > 0$. -/
theorem exists_polar_of_ne_zero {O : EuclideanSpace ℝ (Fin 2)} (hO : O ≠ 0) :
    ∃ θ : ℝ, O 0 = ‖O‖ * Real.cos θ ∧ O 1 = ‖O‖ * Real.sin θ := by
  set r := ‖O‖
  have hr : 0 < r := norm_pos_iff.mpr hO
  have hnorm_sq : O 0 ^ 2 + O 1 ^ 2 = r ^ 2 := by
    have hsq := EuclideanSpace.norm_sq_eq O
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at hsq
    exact hsq.symm
  have hx1 : -1 ≤ O 0 / r := by
    have : (O 0 / r) ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (sq_pos_of_pos hr)]; nlinarith [sq_nonneg (O 1)]
    nlinarith
  have hx2 : O 0 / r ≤ 1 := by
    have : (O 0 / r) ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (sq_pos_of_pos hr)]; nlinarith [sq_nonneg (O 1)]
    nlinarith
  have hsq : Real.sqrt (1 - (O 0 / r) ^ 2) = |O 1 / r| := by
    rw [show 1 - (O 0 / r) ^ 2 = (O 1 / r) ^ 2 by field_simp [hr.ne']; linarith,
      Real.sqrt_sq_eq_abs]
  by_cases hy : 0 ≤ O 1 / r
  · refine ⟨Real.arccos (O 0 / r), ?_, ?_⟩
    · rw [Real.cos_arccos hx1 hx2]; exact (mul_div_cancel₀ _ hr.ne').symm
    · rw [Real.sin_arccos, hsq, abs_of_nonneg hy]; exact (mul_div_cancel₀ _ hr.ne').symm
  · refine ⟨-Real.arccos (O 0 / r), ?_, ?_⟩
    · rw [Real.cos_neg, Real.cos_arccos hx1 hx2]; exact (mul_div_cancel₀ _ hr.ne').symm
    · rw [Real.sin_neg, Real.sin_arccos, hsq, abs_of_neg (lt_of_not_ge hy), neg_neg]
      exact (mul_div_cancel₀ _ hr.ne').symm

/-- Open disk characterization of `Dynamics.ellipseInterior R R` for $R > 0$. -/
theorem mem_ellipseInterior_circle_iff {R : ℝ} (hR : 0 < R) (O : EuclideanSpace ℝ (Fin 2)) :
    O ∈ Dynamics.ellipseInterior R R ↔ ‖O‖ < R := by
  have hnorm_sq : ‖O‖ ^ 2 = O 0 ^ 2 + O 1 ^ 2 := by
    simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq O
  rw [Dynamics.mem_ellipseInterior_iff, ← add_div, div_lt_one (sq_pos_of_pos hR), ← hnorm_sq,
    sq_lt_sq₀ (norm_nonneg O) hR.le]

private lemma inv_smul_mem_unitInterior {R : ℝ} (hR : 0 < R) {O : EuclideanSpace ℝ (Fin 2)}
    (hO : O ∈ Dynamics.ellipseInterior R R) : R⁻¹ • O ∈ Dynamics.ellipseInterior 1 1 := by
  rw [mem_ellipseInterior_circle_iff zero_lt_one, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hR)]
  rw [mem_ellipseInterior_circle_iff hR] at hO
  exact (inv_mul_lt_iff₀ hR).mpr (by simpa using hO)

/-- Iterated circular billiard map for arbitrary radius $R > 0$ and $|p| < R$. -/
theorem iterate_ellipseBilliardMap_circle {R : ℝ} (hR : 0 < R) (n : ℕ) {α p : ℝ}
    (hp : |p| < R) :
    (Dynamics.ellipseBilliardMap R R)^[n] (α, p) = (α + circleTwistAngle n (p / R), p) := by
  induction n with
  | zero => simp [circleTwistAngle_zero_left]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Dynamics.ellipseBilliardMap_circle hR hp,
      circleTwistAngle_def, circleTwistAngle_def]
    exact Prod.ext (by push_cast; ring) rfl

/-- The $n$-th reflected curve in phase space for the ray pencil through $O$ inside the circle
of radius $R$. -/
noncomputable def circleCausticRay (R : ℝ) (O : EuclideanSpace ℝ (Fin 2)) (n : ℕ) (α : ℝ) :
    ℝ × ℝ :=
  (Dynamics.ellipseBilliardMap R R)^[n] (Dynamics.rayPencilCurve O α)

/-- Definitional unfolding of `Papers.arxiv_2406_11074.circleCausticRay`. -/
theorem circleCausticRay_def (R : ℝ) (O : EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    circleCausticRay R O n =
      (Dynamics.ellipseBilliardMap R R)^[n] ∘ Dynamics.rayPencilCurve O :=
  rfl

/-- Explicit closed-form formula on the unit circle ($R = 1$) for $O \in \mathcal{E}_{1,1}^{\circ}$.
-/
theorem circleCausticRay_unitCircle_eq {O : EuclideanSpace ℝ (Fin 2)}
    (hO : O ∈ Dynamics.ellipseInterior 1 1) (n : ℕ) (α : ℝ) :
    circleCausticRay 1 O n α =
      (circlePencilTwistAngle n (O 0) (O 1) α, pencilSupport (O 0) (O 1) α) := by
  have hO' : O 0 ^ 2 + O 1 ^ 2 < 1 := by
    simpa [Dynamics.mem_ellipseInterior_iff] using hO
  have hp : |pencilSupport (O 0) (O 1) α| < 1 := abs_pencilSupport_lt_one hO' α
  rw [circleCausticRay, Dynamics.rayPencilCurve_def]
  change (Dynamics.ellipseBilliardMap 1 1)^[n] (α, pencilSupport (O 0) (O 1) α) = _
  rw [iterate_ellipseBilliardMap_circle zero_lt_one n hp]
  simp only [div_one, circlePencilTwistAngle_def, pencilSupport_def]

/-- Scaling relation between a circle of radius $R > 0$ and the unit circle:
`circleCausticRay R O n α` equals `(v.1, R * v.2)` where `v = circleCausticRay 1 (R⁻¹ • O) n α`.
-/
theorem circleCausticRay_eq_verticalScale {R : ℝ} (hR : 0 < R) {O : EuclideanSpace ℝ (Fin 2)}
    (hO : O ∈ Dynamics.ellipseInterior R R) (n : ℕ) (α : ℝ) :
    circleCausticRay R O n α =
      (let v := circleCausticRay 1 (R⁻¹ • O) n α; (v.1, R * v.2)) := by
  have hO1 := inv_smul_mem_unitInterior hR hO
  have hp1 : |pencilSupport (R⁻¹ * O 0) (R⁻¹ * O 1) α| < 1 := by
    have hO' : (R⁻¹ * O 0) ^ 2 + (R⁻¹ * O 1) ^ 2 < 1 := by
      simpa [Dynamics.mem_ellipseInterior_iff] using hO1
    exact abs_pencilSupport_lt_one hO' α
  have hpR : |O 0 * Real.sin α - O 1 * Real.cos α| < R := by
    have heq : O 0 * Real.sin α - O 1 * Real.cos α =
        R * pencilSupport (R⁻¹ * O 0) (R⁻¹ * O 1) α := by
      rw [pencilSupport_def]; field_simp [hR.ne']
    rw [heq, abs_mul, abs_of_pos hR]
    exact (mul_lt_iff_lt_one_right hR).2 hp1
  rw [circleCausticRay, Dynamics.rayPencilCurve_def,
    iterate_ellipseBilliardMap_circle hR n hpR, circleCausticRay_unitCircle_eq hO1 n α]
  have hdiv : (O 0 * Real.sin α - O 1 * Real.cos α) / R =
      pencilSupport (R⁻¹ * O 0) (R⁻¹ * O 1) α := by
    rw [pencilSupport_def]; field_simp [hR.ne']
  have hmul : R * pencilSupport ((R⁻¹ • O) 0) ((R⁻¹ • O) 1) α =
      O 0 * Real.sin α - O 1 * Real.cos α := by
    rw [pencilSupport_def]; simp only [PiLp.smul_apply, smul_eq_mul]; field_simp [hR.ne']
  simp only [circlePencilTwistAngle_def, PiLp.smul_apply, smul_eq_mul] at ⊢
  exact Prod.ext (by rw [← hdiv]) hmul.symm

private noncomputable def scaleProjEquiv (R : ℝ) (hR : 0 < R) :
    (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := ![R * v 0, R * v 1, v 2]
  invFun v := ![R⁻¹ * v 0, R⁻¹ * v 1, v 2]
  map_add' _ _ := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' _ _ := by ext i; fin_cases i <;> simp [mul_left_comm]
  left_inv v := by ext i; fin_cases i <;> simp [hR.ne']
  right_inv v := by ext i; fin_cases i <;> simp [hR.ne']

private lemma isProjectiveMCuspAt_linearEquiv_iff {m : ℕ} (L : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ))
    {E : ℝ → Fin 3 → ℝ} {s₀ : ℝ} :
    Dynamics.IsProjectiveMCuspAt m (fun s ↦ L (E s)) s₀ ↔
      Dynamics.IsProjectiveMCuspAt m E s₀ := by
  have forward : ∀ (M : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (F : ℝ → Fin 3 → ℝ),
      Dynamics.IsProjectiveMCuspAt m F s₀ →
      Dynamics.IsProjectiveMCuspAt m (fun s ↦ M (F s)) s₀ := by
    intro M F ⟨u, A, hu0, hA, hcusp⟩
    let u' : Fin 3 → ℝ := fun i ↦ dotProduct u (M.symm (Pi.single i 1))
    let A' : (Fin 3 → ℝ) ≃ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) × ℝ) := M.symm.trans A
    have hdot_symm : ∀ w : Fin 3 → ℝ, dotProduct u' w = dotProduct u (M.symm w) := fun w ↦ by
      have hw : w = w 0 • Pi.single 0 (1 : ℝ) + w 1 • Pi.single 1 1 + w 2 • Pi.single 2 1 := by
        ext j; fin_cases j <;> simp
      conv_rhs => rw [hw, map_add, map_add, map_smul, map_smul, map_smul]
      simp only [u', dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hdot : ∀ v : Fin 3 → ℝ, dotProduct u' (M v) = dotProduct u v := fun v ↦ by
      rw [hdot_symm, M.symm_apply_apply]
    refine ⟨u', A', by simpa [hdot] using hu0, fun w ↦ ?_, ?_⟩
    · simp only [A', LinearEquiv.trans_apply, hA, hdot_symm]
    · convert hcusp using 1
      ext s i
      simp only [A', LinearEquiv.trans_apply, hdot, map_smul, M.symm_apply_apply]
  refine ⟨fun h ↦ ?_, forward L E⟩
  convert forward L.symm (fun s ↦ L (E s)) h using 1
  ext s i; simp

private lemma rayCurveWronskian_verticalScale {R : ℝ} {γ : ℝ → ℝ × ℝ} {s : ℝ}
    (hγ : ContDiffAt ℝ 2 γ s) :
    Dynamics.rayCurveWronskian (fun t ↦ ((γ t).1, R * (γ t).2)) s =
      R * Dynamics.rayCurveWronskian γ s := by
  have hp := contDiffAt_snd.comp s hγ
  have hd1_all : deriv (Prod.snd ∘ fun t ↦ ((γ t).1, R * (γ t).2)) =ᶠ[𝓝 s]
      fun t ↦ R * deriv (Prod.snd ∘ γ) t := by
    filter_upwards [hp.eventually (by norm_num)] with t hpt
    change deriv (fun x ↦ R * (Prod.snd ∘ γ) x) t = _
    exact ((hpt.differentiableAt (by norm_num)).hasDerivAt.const_mul R).deriv
  have hd1 : deriv (Prod.snd ∘ fun t ↦ ((γ t).1, R * (γ t).2)) s =
      R * deriv (Prod.snd ∘ γ) s := hd1_all.self_of_nhds
  have hd2 : iteratedDeriv 2 (Prod.snd ∘ fun t ↦ ((γ t).1, R * (γ t).2)) s =
      R * iteratedDeriv 2 (Prod.snd ∘ γ) s := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
      hd1_all.deriv_eq]
    have hdiff : DifferentiableAt ℝ (deriv (Prod.snd ∘ γ)) s :=
      (hp.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
    exact (hdiff.hasDerivAt.const_mul R).deriv
  have hfst1 : deriv (Prod.fst ∘ fun t ↦ ((γ t).1, R * (γ t).2)) s = deriv (Prod.fst ∘ γ) s := rfl
  have hfst2 : iteratedDeriv 2 (Prod.fst ∘ fun t ↦ ((γ t).1, R * (γ t).2)) s =
      iteratedDeriv 2 (Prod.fst ∘ γ) s := rfl
  rw [Dynamics.rayCurveWronskian_apply, Dynamics.rayCurveWronskian_apply, hd1, hd2, hfst1, hfst2]
  change _ * deriv (Prod.fst ∘ γ) s - _ * iteratedDeriv 2 (Prod.fst ∘ γ) s +
      (R * (γ s).2) * (deriv (Prod.fst ∘ γ) s) ^ 3 = _
  ring

private lemma causticProj_verticalScale {R : ℝ} (hR : 0 < R) {γ : ℝ → ℝ × ℝ} {s : ℝ}
    (hγ : DifferentiableAt ℝ γ s) :
    Dynamics.causticProj (fun t ↦ ((γ t).1, R * (γ t).2)) s =
      scaleProjEquiv R hR (Dynamics.causticProj γ s) := by
  have hp : DifferentiableAt ℝ (Prod.snd ∘ γ) s := differentiableAt_snd.comp s hγ
  have hd1 : deriv (Prod.snd ∘ fun t ↦ ((γ t).1, R * (γ t).2)) s =
      R * deriv (Prod.snd ∘ γ) s := by
    change deriv (fun t ↦ R * (Prod.snd ∘ γ) t) s = _
    exact (hp.hasDerivAt.const_mul R).deriv
  have hfst : deriv (Prod.fst ∘ fun t ↦ ((γ t).1, R * (γ t).2)) s = deriv (Prod.fst ∘ γ) s := rfl
  ext i; fin_cases i
  · simp [Dynamics.causticProj_zero, scaleProjEquiv, hd1, hfst]; ring
  · simp [Dynamics.causticProj_one, scaleProjEquiv, hd1, hfst]; ring
  · simp [Dynamics.causticProj_two, scaleProjEquiv, hfst]

private lemma causticAffine_verticalScale {R : ℝ} {γ : ℝ → ℝ × ℝ} {s : ℝ}
    (hγ : DifferentiableAt ℝ γ s) :
    Dynamics.causticAffine (fun t ↦ ((γ t).1, R * (γ t).2)) s =
      R • Dynamics.causticAffine γ s := by
  have hp : DifferentiableAt ℝ (Prod.snd ∘ γ) s := differentiableAt_snd.comp s hγ
  have hd1 : deriv (Prod.snd ∘ fun t ↦ ((γ t).1, R * (γ t).2)) s =
      R * deriv (Prod.snd ∘ γ) s := by
    change deriv (fun t ↦ R * (Prod.snd ∘ γ) t) s = _
    exact (hp.hasDerivAt.const_mul R).deriv
  have hfst : deriv (Prod.fst ∘ fun t ↦ ((γ t).1, R * (γ t).2)) s = deriv (Prod.fst ∘ γ) s := rfl
  ext i; fin_cases i
  · simp [Dynamics.causticAffine_zero, hd1, hfst]; ring
  · simp [Dynamics.causticAffine_one, hd1, hfst]; ring

end PencilAndScaling

/-! ### 2. Analyticity, regularity, and exact inflection classification on the circle -/

section CircleInflections

/-- Real-analyticity of the unit-circle reflected pencil curve `circleCausticRay 1 O n`. -/
theorem analyticAt_circleCausticRay_unit {O : EuclideanSpace ℝ (Fin 2)}
    (hO : O ∈ Dynamics.ellipseInterior 1 1) (n : ℕ) (α : ℝ) :
    AnalyticAt ℝ (circleCausticRay 1 O n) α := by
  have heq : circleCausticRay 1 O n =
      fun t ↦ (circlePencilTwistAngle n (O 0) (O 1) t, pencilSupport (O 0) (O 1) t) :=
    funext (circleCausticRay_unitCircle_eq hO n)
  have hO' : O 0 ^ 2 + O 1 ^ 2 < 1 := by
    simpa [Dynamics.mem_ellipseInterior_iff] using hO
  have hp_an : AnalyticAt ℝ (pencilSupport (O 0) (O 1)) α :=
    ((analyticAt_const.mul (Real.analyticAt_sin.comp analyticAt_id)).sub
      (analyticAt_const.mul (Real.analyticAt_cos.comp analyticAt_id)))
  have htw_an : AnalyticAt ℝ (circlePencilTwistAngle n (O 0) (O 1)) α := by
    change AnalyticAt ℝ (fun t ↦ t + circleTwistAngle n (pencilSupport (O 0) (O 1) t)) α
    exact analyticAt_id.add
      ((analyticAt_circleTwistAngle n (abs_pencilSupport_lt_one hO' α)).comp hp_an)
  rw [heq]; exact htw_an.prod hp_an

/-- Real-analyticity of `circleCausticRay R O n` for any $R > 0$ and
$O \in \mathcal{E}_{R,R}^\circ$. -/
theorem analyticAt_circleCausticRay {R : ℝ} (hR : 0 < R) {O : EuclideanSpace ℝ (Fin 2)}
    (hO : O ∈ Dynamics.ellipseInterior R R) (n : ℕ) (α : ℝ) :
    AnalyticAt ℝ (circleCausticRay R O n) α := by
  have hO1 := inv_smul_mem_unitInterior hR hO
  have heq : circleCausticRay R O n =
      fun t ↦ ((circleCausticRay 1 (R⁻¹ • O) n t).1, R * (circleCausticRay 1 (R⁻¹ • O) n t).2) :=
    funext (circleCausticRay_eq_verticalScale hR hO n)
  rw [heq]
  have h1 := analyticAt_circleCausticRay_unit hO1 n α
  exact (analyticAt_fst.comp h1).prod (analyticAt_const.mul (analyticAt_snd.comp h1))

/-- Everywhere regularity (`deriv ≠ 0`) of `circleCausticRay R O n`. -/
theorem deriv_circleCausticRay_ne_zero {R : ℝ} (hR : 0 < R) {O : EuclideanSpace ℝ (Fin 2)}
    (hO : O ∈ Dynamics.ellipseInterior R R) (n : ℕ) (α : ℝ) :
    deriv (circleCausticRay R O n) α ≠ 0 := by
  have hO1 := inv_smul_mem_unitInterior hR hO
  have hO1' : (R⁻¹ • O) 0 ^ 2 + (R⁻¹ • O) 1 ^ 2 < 1 := by
    simpa [Dynamics.mem_ellipseInterior_iff] using hO1
  have h1 := analyticAt_circleCausticRay_unit hO1 n α
  have hR_eq : circleCausticRay R O n =
      fun t ↦ ((circleCausticRay 1 (R⁻¹ • O) n t).1, R * (circleCausticRay 1 (R⁻¹ • O) n t).2) :=
    funext (circleCausticRay_eq_verticalScale hR hO n)
  have hfst : deriv (Prod.fst ∘ circleCausticRay R O n) α =
      deriv (circlePencilTwistAngle n ((R⁻¹ • O) 0) ((R⁻¹ • O) 1)) α := by
    rw [hR_eq]
    change deriv (fun t ↦ (circleCausticRay 1 (R⁻¹ • O) n t).1) α = _
    simp_rw [circleCausticRay_unitCircle_eq hO1 n]
  have hsnd : deriv (Prod.snd ∘ circleCausticRay R O n) α =
      R * deriv (pencilSupport ((R⁻¹ • O) 0) ((R⁻¹ • O) 1)) α := by
    rw [hR_eq]
    change deriv (fun t ↦ R * (circleCausticRay 1 (R⁻¹ • O) n t).2) α = _
    simp_rw [circleCausticRay_unitCircle_eq hO1 n]
    have hp_d := (hasDerivAt_pencilSupport ((R⁻¹ • O) 0) ((R⁻¹ • O) 1) α).const_mul R
    rw [← deriv_pencilSupport ((R⁻¹ • O) 0) ((R⁻¹ • O) 1) α] at hp_d
    exact hp_d.deriv
  have hcomp : deriv (circleCausticRay R O n) α =
      (deriv (Prod.fst ∘ circleCausticRay R O n) α,
        deriv (Prod.snd ∘ circleCausticRay R O n) α) := by
    have hdiff := (analyticAt_circleCausticRay hR hO n α).differentiableAt
    exact Prod.ext
      ((hasFDerivAt_fst.comp_hasDerivAt α hdiff.hasDerivAt).deriv.symm)
      ((hasFDerivAt_snd.comp_hasDerivAt α hdiff.hasDerivAt).deriv.symm)
  intro hz
  have hz1 : deriv (Prod.fst ∘ circleCausticRay R O n) α = 0 := by
    have := congrArg Prod.fst hz; rwa [hcomp] at this
  have hz2 : deriv (Prod.snd ∘ circleCausticRay R O n) α = 0 := by
    have := congrArg Prod.snd hz; rwa [hcomp] at this
  rw [hsnd, mul_eq_zero] at hz2
  have hp'0 : deriv (pencilSupport ((R⁻¹ • O) 0) ((R⁻¹ • O) 1)) α = 0 :=
    hz2.resolve_left hR.ne'
  rw [hfst, deriv_circlePencilTwistAngle n hO1' α, hp'0, mul_zero, add_zero] at hz1
  norm_num at hz1

/-- Exact equality between `Dynamics.rayCurveWronskian` of `circleCausticRay 1 O n` and
`circlePencilWronskian n (O 0) (O 1)`. -/
theorem rayCurveWronskian_circleCausticRay_unit {O : EuclideanSpace ℝ (Fin 2)}
    (hO : O ∈ Dynamics.ellipseInterior 1 1) (n : ℕ) (α : ℝ) :
    Dynamics.rayCurveWronskian (circleCausticRay 1 O n) α =
      circlePencilWronskian n (O 0) (O 1) α := by
  have heq : circleCausticRay 1 O n =
      fun t ↦ (circlePencilTwistAngle n (O 0) (O 1) t, pencilSupport (O 0) (O 1) t) :=
    funext (circleCausticRay_unitCircle_eq hO n)
  rw [Dynamics.rayCurveWronskian_apply, heq, circlePencilWronskian_def]
  simp only [Function.comp_def, iteratedDeriv_succ, iteratedDeriv_zero]
  ring

/-- Exact inflection classification for circular billiards: for any circle of radius $R > 0$,
non-central interior point $O = \|O\|(\cos\theta, \sin\theta)$, and $n \ge 1$,
`circleCausticRay R O n` has an inflection point at $\alpha$ iff
$\alpha \equiv \theta, \theta + \pi, \theta + \pi/2, \text{ or } \theta - \pi/2 \pmod{2\pi}$. -/
theorem isInflectionPoint_circleCausticRay_iff {R : ℝ} (hR : 0 < R)
    {O : EuclideanSpace ℝ (Fin 2)} (hO : O ∈ Dynamics.ellipseInterior R R) (hO0 : O ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) {θ : ℝ}
    (hθ0 : O 0 = ‖O‖ * Real.cos θ) (hθ1 : O 1 = ‖O‖ * Real.sin θ) (α : ℝ) :
    Dynamics.IsInflectionPoint (circleCausticRay R O n) α ↔
      (α : Real.Angle) = (θ : Real.Angle) ∨
      (α : Real.Angle) = ((θ + Real.pi : ℝ) : Real.Angle) ∨
      (α : Real.Angle) = ((θ + Real.pi / 2 : ℝ) : Real.Angle) ∨
      (α : Real.Angle) = ((θ - Real.pi / 2 : ℝ) : Real.Angle) := by
  have hO1 := inv_smul_mem_unitInterior hR hO
  have hr0 : 0 < ‖O‖ / R := div_pos (norm_pos_iff.mpr hO0) hR
  have hr1 : ‖O‖ / R < 1 := by
    rw [div_lt_one hR]; exact (mem_ellipseInterior_circle_iff hR O).mp hO
  have hO1' : (R⁻¹ • O) 0 ^ 2 + (R⁻¹ • O) 1 ^ 2 < 1 := by
    simpa [Dynamics.mem_ellipseInterior_iff] using hO1
  have hR_cd := (analyticAt_circleCausticRay hR hO n α).contDiffAt (n := 2)
  have h1_cd := (analyticAt_circleCausticRay_unit hO1 n α).contDiffAt (n := 2)
  have hR_eq : circleCausticRay R O n =
      fun t ↦ ((circleCausticRay 1 (R⁻¹ • O) n t).1, R * (circleCausticRay 1 (R⁻¹ • O) n t).2) :=
    funext (circleCausticRay_eq_verticalScale hR hO n)
  rw [Dynamics.isInflectionPoint_iff_rayCurveWronskian_eq_zero hR_cd
    (deriv_circleCausticRay_ne_zero hR hO n α), hR_eq,
    rayCurveWronskian_verticalScale h1_cd, mul_eq_zero, or_iff_right hR.ne']
  change Dynamics.rayCurveWronskian (circleCausticRay 1 (R⁻¹ • O) n) α = 0 ↔ _
  rw [rayCurveWronskian_circleCausticRay_unit hO1 n α,
    circlePencilWronskian_eq_circleInflectionRes n hO1' α]
  have h0_eq : (R⁻¹ • O) 0 = (‖O‖ / R) * Real.cos θ := by
    simp only [PiLp.smul_apply, smul_eq_mul, hθ0]; ring
  have h1_eq : (R⁻¹ • O) 1 = (‖O‖ / R) * Real.sin θ := by
    simp only [PiLp.smul_apply, smul_eq_mul, hθ1]; ring
  rw [h0_eq, h1_eq]
  exact circleInflectionRes_polar_eq_zero_iff hn hr0 hr1 θ α

/-- The four inflection angles $\theta, \theta + \pi, \theta + \pi/2, \theta - \pi/2$ are
pairwise distinct in `Real.Angle`. -/
theorem circleCuspAngles_pairwise_ne (θ : ℝ) :
    [((θ : Real.Angle)), ((θ + Real.pi : ℝ) : Real.Angle),
      ((θ + Real.pi / 2 : ℝ) : Real.Angle),
      ((θ - Real.pi / 2 : ℝ) : Real.Angle)].Nodup := by
  have hpi0 : (Real.pi : Real.Angle) ≠ 0 := by
    rw [ne_eq, Real.Angle.coe_eq_zero_iff]; rintro ⟨k, hk⟩
    rw [zsmul_eq_mul] at hk
    have hk' : (k : ℝ) * 2 = 1 :=
      mul_right_cancel₀ Real.pi_ne_zero (by linarith)
    have hk_int : (k : ℤ) * 2 = 1 := by exact_mod_cast hk'
    omega
  have hpi20 : ((Real.pi / 2 : ℝ) : Real.Angle) ≠ 0 := by
    rw [ne_eq, Real.Angle.coe_eq_zero_iff]; rintro ⟨k, hk⟩
    rw [zsmul_eq_mul] at hk
    have hk' : (k : ℝ) * 4 = 1 :=
      mul_right_cancel₀ Real.pi_ne_zero (by linarith)
    have hk_int : (k : ℤ) * 4 = 1 := by exact_mod_cast hk'
    omega
  have h3pi20 : ((3 * (Real.pi / 2) : ℝ) : Real.Angle) ≠ 0 := by
    rw [ne_eq, Real.Angle.coe_eq_zero_iff]; rintro ⟨k, hk⟩
    rw [zsmul_eq_mul] at hk
    have hk' : (k : ℝ) * 4 = 3 :=
      mul_right_cancel₀ Real.pi_ne_zero (by linarith)
    have hk_int : (k : ℤ) * 4 = 3 := by exact_mod_cast hk'
    omega
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro h; apply hpi0; simpa [Real.Angle.coe_add] using h.symm
  · intro h; apply hpi20; simpa [Real.Angle.coe_add] using h.symm
  · intro h; apply hpi20; simpa [Real.Angle.coe_sub, sub_eq_add_neg] using h
  · intro h; apply hpi20
    have : ((θ + Real.pi : ℝ) : Real.Angle) - (θ : Real.Angle) =
        ((θ + Real.pi / 2 : ℝ) : Real.Angle) - (θ : Real.Angle) := by rw [h]
    simp only [Real.Angle.coe_add, add_sub_cancel_left] at this
    have h2 : (Real.pi : Real.Angle) - ((Real.pi / 2 : ℝ) : Real.Angle) = 0 := by
      rw [this, sub_self]
    rwa [← Real.Angle.coe_sub, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at h2
  · intro h; apply h3pi20
    have hsub : ((θ + Real.pi : ℝ) : Real.Angle) - ((θ - Real.pi / 2 : ℝ) : Real.Angle) = 0 := by
      rw [h, sub_self]
    rw [← Real.Angle.coe_sub,
      show θ + Real.pi - (θ - Real.pi / 2) = 3 * (Real.pi / 2) by ring] at hsub
    exact hsub
  · intro h; apply hpi0
    have hsub : ((θ + Real.pi / 2 : ℝ) : Real.Angle) -
        ((θ - Real.pi / 2 : ℝ) : Real.Angle) = 0 := by rw [h, sub_self]
    rw [← Real.Angle.coe_sub, show θ + Real.pi / 2 - (θ - Real.pi / 2) = Real.pi by ring] at hsub
    exact hsub

/-- The four reflected inflection rays in phase space $\mathbb{R}/2\pi\mathbb{Z} \times \mathbb{R}$
are pairwise distinct. -/
theorem circleCuspReflectedRays_pairwise_ne {R : ℝ} (hR : 0 < R)
    {O : EuclideanSpace ℝ (Fin 2)} (hO : O ∈ Dynamics.ellipseInterior R R) (hO0 : O ≠ 0)
    (n : ℕ) {θ : ℝ} (hθ0 : O 0 = ‖O‖ * Real.cos θ) (hθ1 : O 1 = ‖O‖ * Real.sin θ) :
    let ray : ℝ → Real.Angle × ℝ := fun α ↦
      ((circleCausticRay R O n α).1, (circleCausticRay R O n α).2)
    [ray θ, ray (θ + Real.pi), ray (θ + Real.pi / 2), ray (θ - Real.pi / 2)].Nodup := by
  intro ray
  have hr_pos : 0 < ‖O‖ := norm_pos_iff.mpr hO0
  have hO' : O = WithLp.toLp 2 ![‖O‖ * Real.cos θ, ‖O‖ * Real.sin θ] := by
    ext i; fin_cases i <;> simp [hθ0, hθ1]
  have hp_polar : ∀ α, (Dynamics.rayPencilCurve O α).2 = ‖O‖ * Real.sin (α - θ) := fun α ↦ by
    conv_lhs => rw [hO', lemma_pencil_polar]
  have hray_eq : ∀ α, ray α =
      (((α + circleTwistAngle n (‖O‖ * Real.sin (α - θ) / R) : ℝ) : Real.Angle),
        ‖O‖ * Real.sin (α - θ)) := fun α ↦ by
    have hp : |‖O‖ * Real.sin (α - θ)| < R := by
      rw [abs_mul, abs_of_pos hr_pos]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hr_pos.le)
        (by simpa [mul_one] using (mem_ellipseInterior_circle_iff hR O).mp hO)
    dsimp [ray]
    rw [circleCausticRay, Dynamics.rayPencilCurve_def, show O 0 * Real.sin α - O 1 * Real.cos α =
      (Dynamics.rayPencilCurve O α).2 from rfl, hp_polar,
      iterate_ellipseBilliardMap_circle hR n hp]
    simp only [Real.Angle.coe_add]
  have h0 : ray θ =
      (((θ + (n : ℝ) * Real.pi : ℝ) : Real.Angle), 0) := by
    rw [hray_eq θ, sub_self, Real.sin_zero, mul_zero, zero_div, circleTwistAngle_zero_right]
  have hpi : ray (θ + Real.pi) =
      (((θ + (n : ℝ) * Real.pi + Real.pi : ℝ) : Real.Angle), 0) := by
    rw [hray_eq (θ + Real.pi), add_sub_cancel_left, Real.sin_pi, mul_zero, zero_div,
      circleTwistAngle_zero_right]
    congr 1; congr 1; ring
  have hp2 : (ray (θ + Real.pi / 2)).2 = ‖O‖ := by
    rw [hray_eq]; simp [Real.sin_pi_div_two]
  have hm2 : (ray (θ - Real.pi / 2)).2 = -‖O‖ := by
    rw [hray_eq]; simp [show θ - Real.pi / 2 - θ = -(Real.pi / 2) by ring]
  have hpi0 : (Real.pi : Real.Angle) ≠ 0 := by
    rw [ne_eq, Real.Angle.coe_eq_zero_iff]; rintro ⟨k, hk⟩
    rw [zsmul_eq_mul] at hk
    have hk' : (k : ℝ) * 2 = 1 :=
      mul_right_cancel₀ Real.pi_ne_zero (by linarith)
    have hk_int : (k : ℤ) * 2 = 1 := by exact_mod_cast hk'
    omega
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro h; rw [h0, hpi, Prod.mk.injEq] at h; apply hpi0
    have h1 := congrArg (· - ((θ + (n : ℝ) * Real.pi : ℝ) : Real.Angle)) h.1
    simpa [Real.Angle.coe_add] using h1.symm
  · intro h; have h2 := congrArg Prod.snd h; rw [h0, hp2] at h2; linarith
  · intro h; have h2 := congrArg Prod.snd h; rw [h0, hm2] at h2; linarith
  · intro h; have h2 := congrArg Prod.snd h; rw [hpi, hp2] at h2; linarith
  · intro h; have h2 := congrArg Prod.snd h; rw [hpi, hm2] at h2; linarith
  · intro h; have h2 := congrArg Prod.snd h; rw [hp2, hm2] at h2; linarith

/-- Exact ordinary-inflection characterization: all four inflection points of
`circleCausticRay R O n` ($n \ge 1$, $O \ne 0$) are ordinary. -/
theorem isOrdinaryInflectionPoint_circleCausticRay_iff {R : ℝ} (hR : 0 < R)
    {O : EuclideanSpace ℝ (Fin 2)} (hO : O ∈ Dynamics.ellipseInterior R R) (hO0 : O ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) {θ : ℝ}
    (hθ0 : O 0 = ‖O‖ * Real.cos θ) (hθ1 : O 1 = ‖O‖ * Real.sin θ) (α : ℝ) :
    Dynamics.IsOrdinaryInflectionPoint (circleCausticRay R O n) α ↔
      (α : Real.Angle) = (θ : Real.Angle) ∨
      (α : Real.Angle) = ((θ + Real.pi : ℝ) : Real.Angle) ∨
      (α : Real.Angle) = ((θ + Real.pi / 2 : ℝ) : Real.Angle) ∨
      (α : Real.Angle) = ((θ - Real.pi / 2 : ℝ) : Real.Angle) := by
  have hO1 := inv_smul_mem_unitInterior hR hO
  have hr0 : 0 < ‖O‖ / R := div_pos (norm_pos_iff.mpr hO0) hR
  have hr1 : ‖O‖ / R < 1 := (div_lt_one hR).mpr ((mem_ellipseInterior_circle_iff hR O).mp hO)
  have hR_cd := (analyticAt_circleCausticRay hR hO n α).contDiffAt (n := 3)
  have hreg := deriv_circleCausticRay_ne_zero hR hO n α
  rw [Dynamics.isOrdinaryInflectionPoint_iff_wronskian hR_cd hreg,
    ← Dynamics.isInflectionPoint_iff_rayCurveWronskian_eq_zero (hR_cd.of_le (by norm_num)) hreg,
    isInflectionPoint_circleCausticRay_iff hR hO hO0 hn hθ0 hθ1 α]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  have hW_fn : Dynamics.rayCurveWronskian (circleCausticRay R O n) =
      fun t ↦ R * circlePencilWronskian n ((R⁻¹ • O) 0) ((R⁻¹ • O) 1) t := by
    ext t
    have h1_cd := (analyticAt_circleCausticRay_unit hO1 n t).contDiffAt (n := 2)
    have hR_eq : circleCausticRay R O n = fun x ↦
        ((circleCausticRay 1 (R⁻¹ • O) n x).1, R * (circleCausticRay 1 (R⁻¹ • O) n x).2) :=
      funext (circleCausticRay_eq_verticalScale hR hO n)
    rw [hR_eq, rayCurveWronskian_verticalScale h1_cd,
      rayCurveWronskian_circleCausticRay_unit hO1 n t]
  have hinf1 : circlePencilWronskian n ((R⁻¹ • O) 0) ((R⁻¹ • O) 1) α = 0 := by
    have hW0 := (Dynamics.isInflectionPoint_iff_rayCurveWronskian_eq_zero
      (hR_cd.of_le (by norm_num)) hreg).mp
      ((isInflectionPoint_circleCausticRay_iff hR hO hO0 hn hθ0 hθ1 α).mpr h)
    rw [hW_fn] at hW0
    exact (mul_eq_zero.mp hW0).resolve_left hR.ne'
  have h0_eq : (R⁻¹ • O) 0 = (‖O‖ / R) * Real.cos θ := by
    simp only [PiLp.smul_apply, smul_eq_mul, hθ0]; ring
  have h1_eq : (R⁻¹ • O) 1 = (‖O‖ / R) * Real.sin θ := by
    simp only [PiLp.smul_apply, smul_eq_mul, hθ1]; ring
  have hdiff_W : DifferentiableAt ℝ (circlePencilWronskian n ((R⁻¹ • O) 0) ((R⁻¹ • O) 1)) α := by
    rw [← funext (rayCurveWronskian_circleCausticRay_unit hO1 n)]
    have h1_cd := (analyticAt_circleCausticRay_unit hO1 n α).contDiffAt (n := 3)
    have hα_cd : ContDiffAt ℝ 3 (Prod.fst ∘ circleCausticRay 1 (R⁻¹ • O) n) α :=
      contDiffAt_fst.comp α h1_cd
    have hp_cd : ContDiffAt ℝ 3 (Prod.snd ∘ circleCausticRay 1 (R⁻¹ • O) n) α :=
      contDiffAt_snd.comp α h1_cd
    have hd1α : ContDiffAt ℝ 2 (deriv (Prod.fst ∘ circleCausticRay 1 (R⁻¹ • O) n)) α :=
      hα_cd.derivWithin (m := 2) (by norm_num)
    have hd2α : ContDiffAt ℝ 1 (iteratedDeriv 2 (Prod.fst ∘ circleCausticRay 1 (R⁻¹ • O) n)) α := by
      rw [show iteratedDeriv 2 (Prod.fst ∘ circleCausticRay 1 (R⁻¹ • O) n) =
          deriv (deriv (Prod.fst ∘ circleCausticRay 1 (R⁻¹ • O) n)) from
        funext fun x ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]]
      exact hd1α.derivWithin (m := 1) (by norm_num)
    have hd1p : ContDiffAt ℝ 2 (deriv (Prod.snd ∘ circleCausticRay 1 (R⁻¹ • O) n)) α :=
      hp_cd.derivWithin (m := 2) (by norm_num)
    have hd2p : ContDiffAt ℝ 1 (iteratedDeriv 2 (Prod.snd ∘ circleCausticRay 1 (R⁻¹ • O) n)) α := by
      rw [show iteratedDeriv 2 (Prod.snd ∘ circleCausticRay 1 (R⁻¹ • O) n) =
          deriv (deriv (Prod.snd ∘ circleCausticRay 1 (R⁻¹ • O) n)) from
        funext fun x ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]]
      exact hd1p.derivWithin (m := 1) (by norm_num)
    have hW_cd1 : ContDiffAt ℝ 1
        (Dynamics.rayCurveWronskian (circleCausticRay 1 (R⁻¹ • O) n)) α :=
      ((hd2p.mul (hd1α.of_le (by norm_num))).sub
        ((hd1p.of_le (by norm_num)).mul hd2α)).add
        ((hp_cd.of_le (by norm_num)).mul ((hd1α.of_le (by norm_num)).pow 3))
    exact hW_cd1.differentiableAt one_ne_zero
  rw [hW_fn]
  have hd_eq : deriv (fun t ↦ R * circlePencilWronskian n ((R⁻¹ • O) 0) ((R⁻¹ • O) 1) t) α =
      R * deriv (circlePencilWronskian n ((R⁻¹ • O) 0) ((R⁻¹ • O) 1)) α :=
    (hdiff_W.hasDerivAt.const_mul R).deriv
  rw [hd_eq, h0_eq, h1_eq]
  rw [h0_eq, h1_eq] at hinf1
  exact mul_ne_zero hR.ne' (deriv_circlePencilWronskian_polar_ne_zero hn hr0 hr1 θ α hinf1)

end CircleInflections

/-! ### 3. Ordinary caustic cusps, exact locations, and Theorem 2 -/

section CircleCusps

/-- Any real-analytic regular ray curve $\gamma$ with an ordinary inflection point at $s_0$ has a
projective ordinary cusp on `Dynamics.causticProj γ` at $s_0$. -/
theorem isProjectiveOrdinaryCuspAt_of_isOrdinaryInflectionPoint {γ : ℝ → ℝ × ℝ} {s₀ : ℝ}
    (hγ : AnalyticAt ℝ γ s₀) (hγ' : deriv γ s₀ ≠ 0)
    (hord : Dynamics.IsOrdinaryInflectionPoint γ s₀) :
    Dynamics.IsProjectiveOrdinaryCuspAt (Dynamics.causticProj γ) s₀ := by
  have hcd := hγ.contDiffAt (n := 4)
  obtain ⟨hW0, hW'⟩ := (Dynamics.isOrdinaryInflectionPoint_iff_wronskian
    (hcd.of_le (by norm_num)) hγ').mp hord
  set E₀ := Dynamics.causticProj γ s₀
  have hE0_ne : E₀ ≠ 0 := Dynamics.causticProj_ne_zero (hcd.differentiableAt (by norm_num)) hγ'
  have hdot_pos : 0 < dotProduct E₀ E₀ := by
    have hsq : dotProduct E₀ E₀ = E₀ 0 ^ 2 + E₀ 1 ^ 2 + E₀ 2 ^ 2 := by
      simp [dotProduct, Fin.sum_univ_three]; ring
    rw [hsq]
    by_contra hle; push Not at hle
    have h0 : E₀ 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (E₀ 1), sq_nonneg (E₀ 2)])
    have h1 : E₀ 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (E₀ 0), sq_nonneg (E₀ 2)])
    have h2 : E₀ 2 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (E₀ 0), sq_nonneg (E₀ 1)])
    exact hE0_ne (by ext i; fin_cases i <;> assumption)
  let u : Fin 3 → ℝ := (dotProduct E₀ E₀)⁻¹ • E₀
  have hu : dotProduct u E₀ = 1 := by
    simp [u, smul_eq_mul, inv_mul_cancel₀ hdot_pos.ne']
  obtain ⟨hEt', hdet⟩ := Dynamics.causticProj_normalized_cusp_det hcd hW0 u hu
  exact Dynamics.isProjectiveOrdinaryCuspAt_of_analytic (Dynamics.analyticAt_causticProj hγ)
    (by simp [E₀, hu]) hEt' (by rw [hdet]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hW'))

/-- A $C^2$ ray curve $\gamma$ with non-vanishing Wronskian at $s_0$ cannot have a projective
ordinary cusp on `Dynamics.causticProj γ` at $s_0$. -/
theorem not_isProjectiveOrdinaryCuspAt_of_wronskian_ne_zero {γ : ℝ → ℝ × ℝ} {s₀ : ℝ}
    (hγ : ContDiffAt ℝ 2 γ s₀) (hW : Dynamics.rayCurveWronskian γ s₀ ≠ 0) :
    ¬ Dynamics.IsProjectiveOrdinaryCuspAt (Dynamics.causticProj γ) s₀ := by
  rintro ⟨u, A, hu0, hA, hcusp⟩
  set E := Dynamics.causticProj γ
  have hE_cd : ContDiffAt ℝ 1 E s₀ := Dynamics.contDiffAt_causticProj (n := 1) hγ
  have hE_diff : DifferentiableAt ℝ E s₀ := hE_cd.differentiableAt one_ne_zero
  have hφ_diff : DifferentiableAt ℝ (fun s ↦ (dotProduct u (E s))⁻¹) s₀ := by
    have hd : HasDerivAt (fun s ↦ dotProduct u (E s)) (dotProduct u (deriv E s₀)) s₀ := by
      have := hE_diff.hasDerivAt
      rw [hasDerivAt_pi] at this
      simp only [dotProduct, Fin.sum_univ_three]
      exact (((this 0).const_mul (u 0)).add ((this 1).const_mul (u 1))).add
        ((this 2).const_mul (u 2))
    exact hd.differentiableAt.inv hu0
  set Etilde : ℝ → Fin 3 → ℝ := fun s ↦ (dotProduct u (E s))⁻¹ • E s
  have hEt_diff : DifferentiableAt ℝ Etilde s₀ := hφ_diff.smul hE_diff
  have hcross_self : crossProduct (E s₀) (E s₀) = 0 := by
    ext i; fin_cases i <;> simp
  have hcross : crossProduct (Etilde s₀) (deriv Etilde s₀) ≠ 0 := by
    have hEt' : deriv Etilde s₀ =
        (dotProduct u (E s₀))⁻¹ • deriv E s₀ +
          deriv (fun s ↦ (dotProduct u (E s))⁻¹) s₀ • E s₀ :=
      (hφ_diff.hasDerivAt.smul hE_diff.hasDerivAt).deriv
    change crossProduct ((dotProduct u (E s₀))⁻¹ • E s₀) (deriv Etilde s₀) ≠ 0
    rw [hEt', map_add, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      map_smul, hcross_self, smul_zero, smul_zero, add_zero, smul_smul,
      Dynamics.crossProduct_causticProj_deriv hγ, smul_smul]
    have hℓ_ne : Dynamics.orientedLineCovector (γ s₀) ≠ 0 :=
      Dynamics.orientedLineCovector_ne_zero (γ s₀)
    exact smul_ne_zero (mul_ne_zero (mul_ne_zero (inv_ne_zero hu0) (inv_ne_zero hu0))
      (neg_ne_zero.mpr hW)) hℓ_ne
  have hEt'_ne : deriv Etilde s₀ ≠ 0 := fun hz ↦ by
    rw [hz, map_zero] at hcross; exact hcross rfl
  have huEt_ev : (fun s ↦ dotProduct u (Etilde s)) =ᶠ[𝓝 s₀] fun _ ↦ (1 : ℝ) := by
    have hcont : ContinuousAt (fun s ↦ dotProduct u (E s)) s₀ := by
      have hcE := hE_diff.continuousAt
      simp only [dotProduct, Fin.sum_univ_three]
      exact ((continuousAt_const.mul ((continuous_apply 0).continuousAt.comp hcE)).add
        (continuousAt_const.mul ((continuous_apply 1).continuousAt.comp hcE))).add
        (continuousAt_const.mul ((continuous_apply 2).continuousAt.comp hcE))
    filter_upwards [hcont.eventually_ne hu0] with s hs
    change dotProduct u ((dotProduct u (E s))⁻¹ • E s) = 1
    rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hs]
  have huEt' : dotProduct u (deriv Etilde s₀) = 0 := by
    have hder : HasDerivAt (fun s ↦ dotProduct u (Etilde s))
        (dotProduct u (deriv Etilde s₀)) s₀ := by
      have := hEt_diff.hasDerivAt
      rw [hasDerivAt_pi] at this
      simp only [dotProduct, Fin.sum_univ_three]
      exact (((this 0).const_mul (u 0)).add ((this 1).const_mul (u 1))).add
        ((this 2).const_mul (u 2))
    rw [← hder.deriv, huEt_ev.deriv_eq, deriv_const]
  let e : (Fin 3 → ℝ) ≃L[ℝ] (EuclideanSpace ℝ (Fin 2) × ℝ) := A.toContinuousLinearEquiv
  let fstE : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).comp e.toContinuousLinearMap
  have hproj_diff : DifferentiableAt ℝ (fun s ↦ (A (Etilde s)).1) s₀ :=
    (fstE.differentiableAt.comp s₀ hEt_diff)
  have hproj_deriv : deriv (fun s ↦ (A (Etilde s)).1) s₀ ≠ 0 := by
    have hd : deriv (fun s ↦ (A (Etilde s)).1) s₀ = (A (deriv Etilde s₀)).1 :=
      (fstE.hasFDerivAt.comp_hasDerivAt s₀ hEt_diff.hasDerivAt).deriv
    rw [hd]; intro hz
    have hz2 : (A (deriv Etilde s₀)).2 = 0 := by rw [hA]; exact huEt'
    exact hEt'_ne (A.injective (by rw [map_zero]; exact Prod.ext hz hz2))
  exact Dynamics.not_isOrdinaryCuspAt_of_deriv_ne_zero hproj_diff hproj_deriv hcusp

/-- Exact projective ordinary cusp characterization: for any circle of radius $R > 0$,
non-central interior point $O = \|O\|(\cos\theta, \sin\theta)$, and $n \ge 1$, the projective
caustic `Dynamics.causticProj (circleCausticRay R O n)` has a projective ordinary cusp at $\alpha$
iff $\alpha \equiv \theta, \theta + \pi, \theta + \pi/2, \text{ or } \theta - \pi/2 \pmod{2\pi}$.
-/
theorem isProjectiveOrdinaryCuspAt_circleCaustic_iff {R : ℝ} (hR : 0 < R)
    {O : EuclideanSpace ℝ (Fin 2)} (hO : O ∈ Dynamics.ellipseInterior R R) (hO0 : O ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) {θ : ℝ}
    (hθ0 : O 0 = ‖O‖ * Real.cos θ) (hθ1 : O 1 = ‖O‖ * Real.sin θ) (α : ℝ) :
    Dynamics.IsProjectiveOrdinaryCuspAt
        (Dynamics.causticProj (circleCausticRay R O n)) α ↔
      (α : Real.Angle) = (θ : Real.Angle) ∨
      (α : Real.Angle) = ((θ + Real.pi : ℝ) : Real.Angle) ∨
      (α : Real.Angle) = ((θ + Real.pi / 2 : ℝ) : Real.Angle) ∨
      (α : Real.Angle) = ((θ - Real.pi / 2 : ℝ) : Real.Angle) := by
  have han := analyticAt_circleCausticRay hR hO n α
  have hreg := deriv_circleCausticRay_ne_zero hR hO n α
  constructor
  · intro hcusp
    rw [← isInflectionPoint_circleCausticRay_iff hR hO hO0 hn hθ0 hθ1 α,
      Dynamics.isInflectionPoint_iff_rayCurveWronskian_eq_zero (han.contDiffAt (n := 2)) hreg]
    by_contra hW
    exact not_isProjectiveOrdinaryCuspAt_of_wronskian_ne_zero (han.contDiffAt (n := 2)) hW hcusp
  · intro h
    exact isProjectiveOrdinaryCuspAt_of_isOrdinaryInflectionPoint han hreg
      ((isOrdinaryInflectionPoint_circleCausticRay_iff hR hO hO0 hn hθ0 hθ1 α).mpr h)

/-- An affine ordinary cusp holds whenever a real-analytic regular ray curve $\gamma$ has an
ordinary inflection point with $\alpha'(\alpha_0) \ne 0$. -/
theorem isOrdinaryCuspAt_causticAffine_of_isOrdinaryInflectionPoint {γ : ℝ → ℝ × ℝ} {s₀ : ℝ}
    (hγ : AnalyticAt ℝ γ s₀) (hγ' : deriv γ s₀ ≠ 0)
    (hα' : deriv (Prod.fst ∘ γ) s₀ ≠ 0)
    (hord : Dynamics.IsOrdinaryInflectionPoint γ s₀) :
    Dynamics.IsOrdinaryCuspAt (Dynamics.causticAffine γ) s₀ := by
  have hcd := hγ.contDiffAt (n := 4)
  obtain ⟨hW0, hW'⟩ := (Dynamics.isOrdinaryInflectionPoint_iff_wronskian
    (hcd.of_le (by norm_num)) hγ').mp hord
  obtain ⟨hq', hdet⟩ := Dynamics.causticAffine_cusp_det hcd hα' hW0
  refine Dynamics.isOrdinaryCuspAt_of_analytic (Dynamics.analyticAt_causticAffine hγ hα') hq' ?_
  rw [hdet]
  exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hW')) (pow_ne_zero 3 hα')

/-- Exact projective and affine cusp locations (and affine ordinary cusps when finite) at the four
cusp angles on a circle of radius $R > 0$. -/
theorem circleCaustic_cusp_locations {R : ℝ} (hR : 0 < R)
    {O : EuclideanSpace ℝ (Fin 2)} (hO : O ∈ Dynamics.ellipseInterior R R) (hO0 : O ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) {θ : ℝ}
    (hθ0 : O 0 = ‖O‖ * Real.cos θ) (hθ1 : O 1 = ‖O‖ * Real.sin θ) :
    let E := Dynamics.causticProj (circleCausticRay R O n)
    let Γ := Dynamics.causticAffine (circleCausticRay R O n)
    -- 1. Radial line cusp at α₀ = θ (affine when 1 - 2 n ‖O‖ / R ≠ 0, at infinity when = 0)
    (O 1 * E θ 0 - O 0 * E θ 1 = 0 ∧
      (1 - 2 * (n : ℝ) * (‖O‖ / R) = 0 → E θ 2 = 0) ∧
      (1 - 2 * (n : ℝ) * (‖O‖ / R) ≠ 0 →
        Dynamics.IsOrdinaryCuspAt Γ θ ∧
        Γ θ = ((-1 : ℝ) ^ n / (1 - 2 * (n : ℝ) * (‖O‖ / R))) • O)) ∧
    -- 2. Radial line cusp at α₀ = θ + π (always finite)
    (O 1 * E (θ + Real.pi) 0 - O 0 * E (θ + Real.pi) 1 = 0 ∧
      Dynamics.IsOrdinaryCuspAt Γ (θ + Real.pi) ∧
      Γ (θ + Real.pi) = ((-1 : ℝ) ^ n / (1 + 2 * (n : ℝ) * (‖O‖ / R))) • O) ∧
    -- 3. Concentric circle cusp at α₀ = θ + π/2 (always finite)
    (Dynamics.IsOrdinaryCuspAt Γ (θ + Real.pi / 2) ∧
      ‖Γ (θ + Real.pi / 2)‖ = ‖O‖) ∧
    -- 4. Concentric circle cusp at α₀ = θ - π/2 (always finite)
    (Dynamics.IsOrdinaryCuspAt Γ (θ - Real.pi / 2) ∧
      ‖Γ (θ - Real.pi / 2)‖ = ‖O‖) := by
  have hO1 := inv_smul_mem_unitInterior hR hO
  have hO1' : (R⁻¹ • O) 0 ^ 2 + (R⁻¹ • O) 1 ^ 2 < 1 := by
    simpa [Dynamics.mem_ellipseInterior_iff] using hO1
  set r1 := ‖O‖ / R
  have hr1_pos : 0 < r1 := div_pos (norm_pos_iff.mpr hO0) hR
  have h0_eq : (R⁻¹ • O) 0 = r1 * Real.cos θ := by
    simp only [PiLp.smul_apply, smul_eq_mul, hθ0, r1]; ring
  have h1_eq : (R⁻¹ • O) 1 = r1 * Real.sin θ := by
    simp only [PiLp.smul_apply, smul_eq_mul, hθ1, r1]; ring
  have hR_eq : circleCausticRay R O n = fun t ↦
      ((circleCausticRay 1 (R⁻¹ • O) n t).1, R * (circleCausticRay 1 (R⁻¹ • O) n t).2) :=
    funext (circleCausticRay_eq_verticalScale hR hO n)
  have h1_eq_p : circleCausticRay 1 (R⁻¹ • O) n =
      fun t ↦ (circlePencilTwistAngle n ((R⁻¹ • O) 0) ((R⁻¹ • O) 1) t,
        pencilSupport ((R⁻¹ • O) 0) ((R⁻¹ • O) 1) t) :=
    funext (circleCausticRay_unitCircle_eq hO1 n)
  have hp_polar : ∀ α, pencilSupport ((R⁻¹ • O) 0) ((R⁻¹ • O) 1) α =
      r1 * Real.sin (α - θ) := fun α ↦ by
    rw [h0_eq, h1_eq, pencilSupport_polar]
  have hdp_polar : ∀ α, deriv (pencilSupport ((R⁻¹ • O) 0) ((R⁻¹ • O) 1)) α =
      r1 * Real.cos (α - θ) := fun α ↦ by
    rw [deriv_pencilSupport, h0_eq, h1_eq, Real.cos_sub]; ring
  have hfst_d : ∀ α, deriv (Prod.fst ∘ circleCausticRay R O n) α =
      1 + (-2 * (n : ℝ) / Real.sqrt (1 - (r1 * Real.sin (α - θ)) ^ 2)) *
        (r1 * Real.cos (α - θ)) := fun α ↦ by
    rw [hR_eq]
    change deriv (Prod.fst ∘ circleCausticRay 1 (R⁻¹ • O) n) α = _
    rw [h1_eq_p]; change deriv (circlePencilTwistAngle n ((R⁻¹ • O) 0) ((R⁻¹ • O) 1)) α = _
    rw [deriv_circlePencilTwistAngle n hO1' α, hp_polar, hdp_polar]
  have hsnd_d : ∀ α, deriv (Prod.snd ∘ circleCausticRay R O n) α =
      R * (r1 * Real.cos (α - θ)) := fun α ↦ by
    rw [hR_eq]; change deriv (fun t ↦ R * (circleCausticRay 1 (R⁻¹ • O) n t).2) α = _
    rw [h1_eq_p]
    have hd := (hasDerivAt_pencilSupport ((R⁻¹ • O) 0) ((R⁻¹ • O) 1) α).const_mul R
    rw [← deriv_pencilSupport ((R⁻¹ • O) 0) ((R⁻¹ • O) 1) α] at hd
    change deriv (fun t ↦ R * pencilSupport ((R⁻¹ • O) 0) ((R⁻¹ • O) 1) t) α = _
    rw [hd.deriv, hdp_polar]
  have hval : ∀ α, circleCausticRay R O n α =
      (α + circleTwistAngle n (r1 * Real.sin (α - θ)), ‖O‖ * Real.sin (α - θ)) := fun α ↦ by
    rw [hR_eq, h1_eq_p]; dsimp only; rw [circlePencilTwistAngle_def, hp_polar]
    exact Prod.ext rfl (by simp only [r1]; field_simp [hR.ne'])
  have hsin_npi : ∀ (k : ℕ) (x : ℝ), Real.sin (x + k * Real.pi) = (-1 : ℝ) ^ k * Real.sin x := by
    intro k x; induction k with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, show x + (↑m + 1) * Real.pi = (x + ↑m * Real.pi) + Real.pi by ring,
        Real.sin_add_pi, ih, pow_succ]; ring
  have hcos_npi : ∀ (k : ℕ) (x : ℝ), Real.cos (x + k * Real.pi) = (-1 : ℝ) ^ k * Real.cos x := by
    intro k x; induction k with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, show x + (↑m + 1) * Real.pi = (x + ↑m * Real.pi) + Real.pi by ring,
        Real.cos_add_pi, ih, pow_succ]; ring
  have hord_at : ∀ α : ℝ, ((α : Real.Angle) = (θ : Real.Angle) ∨
      (α : Real.Angle) = ((θ + Real.pi : ℝ) : Real.Angle) ∨
      (α : Real.Angle) = ((θ + Real.pi / 2 : ℝ) : Real.Angle) ∨
      (α : Real.Angle) = ((θ - Real.pi / 2 : ℝ) : Real.Angle)) →
      Dynamics.IsOrdinaryInflectionPoint (circleCausticRay R O n) α := fun α h ↦
    (isOrdinaryInflectionPoint_circleCausticRay_iff hR hO hO0 hn hθ0 hθ1 α).mpr h
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · -- E(θ) lies on line through O
    rw [Dynamics.causticProj_zero, Dynamics.causticProj_one, hval θ, hsnd_d θ]
    simp only [sub_self, Real.sin_zero, Real.cos_zero, mul_zero, zero_mul,
      circleTwistAngle_zero_right, add_zero, sub_zero]
    rw [hcos_npi, hsin_npi, hθ0, hθ1]
    ring
  · -- E(θ)₂ = 0 when 1 - 2nr₁ = 0
    intro hz; rw [Dynamics.causticProj_two, hfst_d θ]
    simp only [sub_self, Real.sin_zero, Real.cos_zero, mul_zero, zero_pow two_ne_zero, sub_zero,
      Real.sqrt_one, div_one, mul_one]
    linarith
  · -- Γ(θ) when 1 - 2nr₁ ≠ 0
    intro hne
    have hfst : deriv (Prod.fst ∘ circleCausticRay R O n) θ ≠ 0 := by
      rw [hfst_d θ]
      simp only [sub_self, Real.sin_zero, Real.cos_zero, mul_zero, zero_pow two_ne_zero, sub_zero,
        Real.sqrt_one, div_one, mul_one]
      intro h; apply hne; linarith
    refine ⟨isOrdinaryCuspAt_causticAffine_of_isOrdinaryInflectionPoint
      (analyticAt_circleCausticRay hR hO n θ) (deriv_circleCausticRay_ne_zero hR hO n θ) hfst
      (hord_at θ (Or.inl rfl)), ?_⟩
    have hRne : R - ‖O‖ * (n : ℝ) * 2 ≠ 0 := by
      intro h; apply hne; dsimp [r1]; field_simp [hR.ne']; linarith
    rw [Dynamics.causticAffine_def, hval θ, hsnd_d θ, hfst_d θ]
    simp only [sub_self, Real.sin_zero, Real.cos_zero, mul_zero, zero_mul,
      circleTwistAngle_zero_right, mul_one]
    rw [hcos_npi, hsin_npi]
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, PiLp.smul_apply, smul_eq_mul]
      rw [hθ0]; dsimp only [r1]
      have hsq : Real.sqrt (1 - 0 ^ 2) = 1 := by norm_num
      rw [hsq]; field_simp [hR.ne', hne, hRne]; ring
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        PiLp.smul_apply, smul_eq_mul]
      rw [hθ1]; dsimp only [r1]
      have hsq : Real.sqrt (1 - 0 ^ 2) = 1 := by norm_num
      rw [hsq]; field_simp [hR.ne', hne, hRne]; ring
  · -- E(θ + π) lies on line through O
    rw [Dynamics.causticProj_zero, Dynamics.causticProj_one, hval (θ + Real.pi),
      hsnd_d (θ + Real.pi)]
    simp only [add_sub_cancel_left, Real.sin_pi, Real.cos_pi, mul_zero, zero_mul,
      circleTwistAngle_zero_right, sub_zero]
    rw [show θ + Real.pi + ↑n * Real.pi = (θ + Real.pi) + ↑n * Real.pi by ring,
      hcos_npi, hsin_npi, Real.cos_add_pi, Real.sin_add_pi, hθ0, hθ1]
    ring
  · -- IsOrdinaryCuspAt Γ (θ + π)
    have hfst : deriv (Prod.fst ∘ circleCausticRay R O n) (θ + Real.pi) ≠ 0 := by
      rw [hfst_d (θ + Real.pi)]
      simp only [add_sub_cancel_left, Real.sin_pi, Real.cos_pi, mul_zero, zero_pow two_ne_zero,
        sub_zero, Real.sqrt_one, div_one]
      have : 0 < 1 + 2 * (n : ℝ) * r1 := by positivity
      linarith
    exact isOrdinaryCuspAt_causticAffine_of_isOrdinaryInflectionPoint
      (analyticAt_circleCausticRay hR hO n (θ + Real.pi))
      (deriv_circleCausticRay_ne_zero hR hO n (θ + Real.pi)) hfst
      (hord_at (θ + Real.pi) (Or.inr (Or.inl rfl)))
  · -- Γ(θ + π) exact point on line through O
    rw [Dynamics.causticAffine_def, hval (θ + Real.pi), hsnd_d (θ + Real.pi),
      hfst_d (θ + Real.pi)]
    simp only [add_sub_cancel_left, Real.sin_pi, Real.cos_pi, mul_zero, zero_mul,
      circleTwistAngle_zero_right, zero_pow two_ne_zero, sub_zero, Real.sqrt_one, div_one]
    rw [show θ + Real.pi + ↑n * Real.pi = (θ + Real.pi) + ↑n * Real.pi by ring,
      hcos_npi, hsin_npi, Real.cos_add_pi, Real.sin_add_pi]
    have hpos : 1 + 2 * (n : ℝ) * r1 ≠ 0 := by positivity
    have hRpos : R + ‖O‖ * (n : ℝ) * 2 ≠ 0 := by positivity
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, PiLp.smul_apply, smul_eq_mul]
      rw [hθ0]; dsimp only [r1]; field_simp [hR.ne', hpos, hRpos]; ring
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        PiLp.smul_apply, smul_eq_mul]
      rw [hθ1]; dsimp only [r1]; field_simp [hR.ne', hpos, hRpos]; ring
  · -- IsOrdinaryCuspAt Γ (θ + π/2)
    have hfst : deriv (Prod.fst ∘ circleCausticRay R O n) (θ + Real.pi / 2) ≠ 0 := by
      rw [hfst_d]; simp
    exact isOrdinaryCuspAt_causticAffine_of_isOrdinaryInflectionPoint
      (analyticAt_circleCausticRay hR hO n (θ + Real.pi / 2))
      (deriv_circleCausticRay_ne_zero hR hO n (θ + Real.pi / 2)) hfst
      (hord_at (θ + Real.pi / 2) (Or.inr (Or.inr (Or.inl rfl))))
  · -- ‖Γ(θ + π/2)‖ = ‖O‖
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Dynamics.causticAffine_zero,
      Dynamics.causticAffine_one, hval (θ + Real.pi / 2), hsnd_d (θ + Real.pi / 2),
      hfst_d (θ + Real.pi / 2), add_sub_cancel_left, Real.cos_pi_div_two, Real.sin_pi_div_two,
      mul_zero, zero_mul, add_zero, div_one, mul_one]
    set αn := θ + Real.pi / 2 + circleTwistAngle n r1
    rw [show (‖O‖ * Real.sin αn) ^ 2 + (-‖O‖ * Real.cos αn) ^ 2 =
      ‖O‖ ^ 2 * (Real.sin αn ^ 2 + Real.cos αn ^ 2) by ring, Real.sin_sq_add_cos_sq, mul_one,
      Real.sqrt_sq (norm_nonneg O)]
  · -- IsOrdinaryCuspAt Γ (θ - π/2)
    have hfst : deriv (Prod.fst ∘ circleCausticRay R O n) (θ - Real.pi / 2) ≠ 0 := by
      rw [hfst_d]; simp [show θ - Real.pi / 2 - θ = -(Real.pi / 2) by ring]
    exact isOrdinaryCuspAt_causticAffine_of_isOrdinaryInflectionPoint
      (analyticAt_circleCausticRay hR hO n (θ - Real.pi / 2))
      (deriv_circleCausticRay_ne_zero hR hO n (θ - Real.pi / 2)) hfst
      (hord_at (θ - Real.pi / 2) (Or.inr (Or.inr (Or.inr rfl))))
  · -- ‖Γ(θ - π/2)‖ = ‖O‖
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Dynamics.causticAffine_zero,
      Dynamics.causticAffine_one, hval (θ - Real.pi / 2), hsnd_d (θ - Real.pi / 2),
      hfst_d (θ - Real.pi / 2), show θ - Real.pi / 2 - θ = -(Real.pi / 2) by ring, Real.cos_neg,
      Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two, mul_zero, zero_mul, add_zero,
      div_one, mul_neg, mul_one]
    set αn := θ - Real.pi / 2 + circleTwistAngle n (-r1)
    rw [show (-‖O‖ * Real.sin αn) ^ 2 + (- -‖O‖ * Real.cos αn) ^ 2 =
      ‖O‖ ^ 2 * (Real.sin αn ^ 2 + Real.cos αn ^ 2) by ring, Real.sin_sq_add_cos_sq, mul_one,
      Real.sqrt_sq (norm_nonneg O)]

/-- Exact four ordinary cusps on the $n$-th circle caustic: for every circle
$C = \partial\mathcal{E}_{R,R}$ of radius $R > 0$, non-central interior point
$O \in \mathcal{E}_{R,R}^{\circ} \setminus \{0\}$, and every $n \ge 1$, there exist four angles
$\alpha_1, \alpha_2, \alpha_3, \alpha_4 \in \mathbb{R}$ (pairwise distinct modulo $2\pi$, with
pairwise distinct reflected rays in phase space $\mathbb{R}/2\pi\mathbb{Z} \times \mathbb{R}$)
such that:
1. Both inflection points of the $n$-th reflected pencil curve `circleCausticRay R O n` and
   projective ordinary cusps of `Dynamics.causticProj (circleCausticRay R O n)` occur **precisely**
   at angles congruent modulo $2\pi$ to one of $\alpha_1, \alpha_2, \alpha_3, \alpha_4$, and all
   four are ordinary inflection points and projective ordinary cusps.
2. The first two cusps ($\alpha_1, \alpha_2$) lie on the projective line through $O$ and the center
   $(0, 0)$ (and are affine ordinary cusps on $\mathbb{R}\cdot O$ whenever finite, with $\alpha_2$
   always finite and $\alpha_1$ at infinity iff $2 n \|O\| = R$).
3. The remaining two cusps ($\alpha_3, \alpha_4$) are always finite affine ordinary cusps lying on
   the circle $\{q \in \mathbb{R}^2 \mid \|q\| = \|O\|\}$ through $O$ concentric with $C$. -/
theorem theorem_two_circle_caustic_cusps {R : ℝ} (hR : 0 < R)
    {O : EuclideanSpace ℝ (Fin 2)} (hO : O ∈ Dynamics.ellipseInterior R R) (hO0 : O ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ α₁ α₂ α₃ α₄ : ℝ,
      [(α₁ : Real.Angle), (α₂ : Real.Angle), (α₃ : Real.Angle), (α₄ : Real.Angle)].Nodup ∧
      [(((circleCausticRay R O n α₁).1 : Real.Angle), (circleCausticRay R O n α₁).2),
       (((circleCausticRay R O n α₂).1 : Real.Angle), (circleCausticRay R O n α₂).2),
       (((circleCausticRay R O n α₃).1 : Real.Angle), (circleCausticRay R O n α₃).2),
       (((circleCausticRay R O n α₄).1 : Real.Angle), (circleCausticRay R O n α₄).2)].Nodup ∧
      (∀ α : ℝ,
        Dynamics.IsInflectionPoint (circleCausticRay R O n) α ↔
          (α : Real.Angle) = α₁ ∨ (α : Real.Angle) = α₂ ∨
          (α : Real.Angle) = α₃ ∨ (α : Real.Angle) = α₄) ∧
      (∀ α : ℝ,
        Dynamics.IsOrdinaryInflectionPoint (circleCausticRay R O n) α ↔
          (α : Real.Angle) = α₁ ∨ (α : Real.Angle) = α₂ ∨
          (α : Real.Angle) = α₃ ∨ (α : Real.Angle) = α₄) ∧
      (∀ α : ℝ,
        Dynamics.IsProjectiveOrdinaryCuspAt (Dynamics.causticProj (circleCausticRay R O n)) α ↔
          (α : Real.Angle) = α₁ ∨ (α : Real.Angle) = α₂ ∨
          (α : Real.Angle) = α₃ ∨ (α : Real.Angle) = α₄) ∧
      (O 1 * Dynamics.causticProj (circleCausticRay R O n) α₁ 0 -
          O 0 * Dynamics.causticProj (circleCausticRay R O n) α₁ 1 = 0 ∧
        (1 - 2 * (n : ℝ) * (‖O‖ / R) ≠ 0 →
          Dynamics.IsOrdinaryCuspAt (Dynamics.causticAffine (circleCausticRay R O n)) α₁ ∧
          ∃ c : ℝ, Dynamics.causticAffine (circleCausticRay R O n) α₁ = c • O)) ∧
      (O 1 * Dynamics.causticProj (circleCausticRay R O n) α₂ 0 -
          O 0 * Dynamics.causticProj (circleCausticRay R O n) α₂ 1 = 0 ∧
        Dynamics.IsOrdinaryCuspAt (Dynamics.causticAffine (circleCausticRay R O n)) α₂ ∧
        ∃ c : ℝ, Dynamics.causticAffine (circleCausticRay R O n) α₂ = c • O) ∧
      (Dynamics.IsOrdinaryCuspAt (Dynamics.causticAffine (circleCausticRay R O n)) α₃ ∧
        ‖Dynamics.causticAffine (circleCausticRay R O n) α₃‖ = ‖O‖) ∧
      (Dynamics.IsOrdinaryCuspAt (Dynamics.causticAffine (circleCausticRay R O n)) α₄ ∧
        ‖Dynamics.causticAffine (circleCausticRay R O n) α₄‖ = ‖O‖) := by
  obtain ⟨θ, hθ0, hθ1⟩ := exists_polar_of_ne_zero hO0
  refine ⟨θ, θ + Real.pi, θ + Real.pi / 2, θ - Real.pi / 2,
    circleCuspAngles_pairwise_ne θ,
    circleCuspReflectedRays_pairwise_ne hR hO hO0 n hθ0 hθ1,
    isInflectionPoint_circleCausticRay_iff hR hO hO0 hn hθ0 hθ1,
    isOrdinaryInflectionPoint_circleCausticRay_iff hR hO hO0 hn hθ0 hθ1,
    isProjectiveOrdinaryCuspAt_circleCaustic_iff hR hO hO0 hn hθ0 hθ1,
    ?_⟩
  obtain ⟨⟨hl1, _, hfin1⟩, ⟨hl2, hc2, hp2⟩, hc3, hc4⟩ :=
    circleCaustic_cusp_locations hR hO hO0 hn hθ0 hθ1
  exact ⟨⟨hl1, fun hne ↦ ⟨(hfin1 hne).1, _, (hfin1 hne).2⟩⟩,
    ⟨hl2, hc2, _, hp2⟩, hc3, hc4⟩

/-- Concrete unit-circle witness with a projective ordinary cusp at infinity: for $O = (1/4, 0)$
and $n = 2$, $\alpha_1 = 0$ gives an ordinary projective cusp at infinity (`causticProj` has
vanishing third coordinate), while $\alpha_2 = \pi$, $\alpha_3 = \pi/2$, and $\alpha_4 = -\pi/2$
give finite affine ordinary cusps. -/
theorem circleCaustic_cusp_at_infinity_witness :
    let O : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 0]
    O ∈ Dynamics.ellipseInterior 1 1 ∧ O ≠ 0 ∧
      Dynamics.IsProjectiveOrdinaryCuspAt (Dynamics.causticProj (circleCausticRay 1 O 2)) 0 ∧
      Dynamics.causticProj (circleCausticRay 1 O 2) 0 2 = 0 ∧
      Dynamics.IsOrdinaryCuspAt (Dynamics.causticAffine (circleCausticRay 1 O 2)) Real.pi ∧
      Dynamics.IsOrdinaryCuspAt (Dynamics.causticAffine (circleCausticRay 1 O 2)) (Real.pi / 2) ∧
      ‖Dynamics.causticAffine (circleCausticRay 1 O 2) (Real.pi / 2)‖ = ‖O‖ := by
  intro O
  have hO_int : O ∈ Dynamics.ellipseInterior 1 1 := by
    rw [Dynamics.mem_ellipseInterior_iff]; norm_num [O]
  have hO0 : O ≠ 0 := by
    intro h; have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num [O] at this
  have hnorm : ‖O‖ = 1 / 4 := by
    rw [EuclideanSpace.norm_eq]
    simp only [O, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]
    rw [show |(1 / 4 : ℝ)| ^ 2 + |(0 : ℝ)| ^ 2 = (1 / 4 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hθ0 : O 0 = ‖O‖ * Real.cos 0 := by
    rw [hnorm, Real.cos_zero, mul_one]; simp [O]
  have hθ1 : O 1 = ‖O‖ * Real.sin 0 := by simp [O]
  have hproj0 : Dynamics.IsProjectiveOrdinaryCuspAt
      (Dynamics.causticProj (circleCausticRay 1 O 2)) 0 :=
    (isProjectiveOrdinaryCuspAt_circleCaustic_iff zero_lt_one hO_int hO0
      (by norm_num : 1 ≤ 2) hθ0 hθ1 0).mpr (Or.inl rfl)
  obtain ⟨⟨_, hinf0, _⟩, ⟨_, hcpi, _⟩, ⟨hcp2, hnp2⟩, _⟩ :=
    circleCaustic_cusp_locations zero_lt_one hO_int hO0 (by norm_num : 1 ≤ 2) hθ0 hθ1
  refine ⟨hO_int, hO0, hproj0, hinf0 (by rw [hnorm]; norm_num),
    by simpa using hcpi, by simpa using hcp2, by simpa using hnp2⟩

/-- Counterexample distinguishing sine from cosine in the on-axis pencil equation: for
$O = (1/2, 0)$ inside the unit circle ($0 < 1/2 < 1$), the ray $(0, (1/2)\cos 0) = (0, 1/2)$ is not
incident to $O$, whereas the pencil curve `Dynamics.rayPencilCurve O` satisfies
$p(\alpha) = (1/2)\sin\alpha$, with `(Dynamics.rayPencilCurve O 0) = (0, 0)` incident to $O$ and
`(Dynamics.rayPencilCurve O 0).2 ≠ (1/2) * Real.cos 0`. -/
theorem erratum_sec43_pencil_cos_vs_sin :
    let O : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
    O ∈ Dynamics.ellipseInterior 1 1 ∧ O ≠ 0 ∧
      ¬ Dynamics.IsIncidentToRay (0, (1 / 2 : ℝ) * Real.cos 0) O ∧
      (∀ α : ℝ, (Dynamics.rayPencilCurve O α).2 = (1 / 2 : ℝ) * Real.sin α) ∧
      Dynamics.IsIncidentToRay (Dynamics.rayPencilCurve O 0) O ∧
      (Dynamics.rayPencilCurve O 0).2 ≠ (1 / 2 : ℝ) * Real.cos 0 := by
  intro O
  refine ⟨by rw [Dynamics.mem_ellipseInterior_iff]; norm_num [O],
    fun h ↦ by have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num [O] at this,
    by rw [Dynamics.isIncidentToRay_iff]; norm_num [O],
    fun α ↦ by simp [O, Dynamics.rayPencilCurve_snd],
    Dynamics.isIncidentToRay_rayPencilCurve O 0,
    by simp [O, Dynamics.rayPencilCurve_snd]⟩

end CircleCusps

end Papers.arxiv_2406_11074
