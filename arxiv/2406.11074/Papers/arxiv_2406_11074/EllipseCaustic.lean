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

public import PaperLib.Dynamics.Billiard.OrdinaryCusp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Papers.arxiv_2406_11074.EllipseAxialCases

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2406_11074.CircleCaustic

/-!
# Four Confocal Cusps on Elliptic Billiard Caustics (Theorem 1 and Remark 2(a)–(c))

Formalization of Theorem 1 and Remark 2(a), 2(b), and 2(c) of Bor, Spivakovsky, and Tabachnikov,
*Cusps of caustics by reflection in ellipses* (`main.tex`), uniting the confocal ellipse/hyperbola
inflection theorem (`Papers.arxiv_2406_11074.EllipseCausticCases`), axial glide-reflection
symmetry and Möbius axis bridges (`Papers.arxiv_2406_11074.EllipseAxialCases`), and the circular
limit (`Papers.arxiv_2406_11074.CircleCaustic`).

## Main declarations

* **Angle periodicity and phase-space injectivity**:
  `Papers.arxiv_2406_11074.ellipseCausticRay_add_int_mul_two_pi`,
  `Papers.arxiv_2406_11074.isInflectionPoint_and_causticProj_of_angle_eq`,
  `Papers.arxiv_2406_11074.ellipseCausticRay_angle_injective`.
* **Main theorem (`thm:one`) and Remark 2(a)–(c)**:
  `Papers.arxiv_2406_11074.theorem_one_ellipse_caustic_cusps`,
  `Papers.arxiv_2406_11074.remark_2a_axial_cusp_coords`,
  `Papers.arxiv_2406_11074.remark_2c_focus_caustic`.
* **Concrete intended-domain witnesses and source-erratum disproof**:
  `Papers.arxiv_2406_11074.theorem_one_5_3_witness`,
  `Papers.arxiv_2406_11074.theorem_one_majorAxis_witness`,
  `Papers.arxiv_2406_11074.theorem_one_center_witness`,
  `Papers.arxiv_2406_11074.erratum_case1_lam_range`.

## Source correspondence

Corresponds to `main.tex`:
* Section 1 & Section 3, Theorem 1 and Remark 2(a)–(b):
  `theorem_one_ellipse_caustic_cusps`, `remark_2a_axial_cusp_coords`.
* Section 1, Remark 2(c): `remark_2c_focus_caustic`.

## Formalization Notes

In `main.tex`, Section 3, Case 1 (line 462), the confocal ellipse
parameter is written $b^2 < \lambda_0 < a^2$; the actual range is $0 < \lambda_E(O) < b^2$, while
$b^2 < \lambda_H(O) < a^2$ is the confocal hyperbola range (cf. Section 2.1, line 319). See
`erratum_case1_lam_range` and `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2406_11074

/-! ### 1. Angle periodicity and phase-space injectivity -/

section PeriodicityAndInjectivity

/-- $2\pi$-shift equivariance of `ellipseCausticRay a b O n`. -/
theorem ellipseCausticRay_add_int_mul_two_pi (a b : ℝ) (O : EuclideanSpace ℝ (Fin 2)) (n : ℕ)
    (α : ℝ) (k : ℤ) :
    ellipseCausticRay a b O n (α + (k : ℝ) * (2 * Real.pi)) =
      ((ellipseCausticRay a b O n α).1 + (k : ℝ) * (2 * Real.pi),
        (ellipseCausticRay a b O n α).2) := by
  have hpen : Dynamics.rayPencilCurve O (α + (k : ℝ) * (2 * Real.pi)) =
      ((Dynamics.rayPencilCurve O α).1 + ((2 * k : ℤ) : ℝ) * Real.pi,
        (Dynamics.rayPencilCurve O α).2) := by
    refine Prod.ext (by push_cast; simp; ring) ?_
    simp [Dynamics.rayPencilCurve_snd, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
  rw [ellipseCausticRay_def, hpen, iterate_ellipseBilliardMap_add_int_mul_pi]
  refine Prod.ext ?_ rfl
  rw [ellipseCausticRay_def]; push_cast; ring

/-- Equality of initial ray angles modulo $2\pi$ preserves the reflected phase-space point in
`Real.Angle × ℝ`, the inflection property, and the projective caustic point. -/
theorem isInflectionPoint_and_causticProj_of_angle_eq {a b : ℝ} (hb : 0 < b) (hba : b ≤ a)
    {O : EuclideanSpace ℝ (Fin 2)} (hO : O ∈ Dynamics.ellipseInterior a b) (n : ℕ)
    {α β : ℝ} (hαβ : (α : Real.Angle) = (β : Real.Angle)) :
    (((ellipseCausticRay a b O n α).1 : Real.Angle) =
        ((ellipseCausticRay a b O n β).1 : Real.Angle)) ∧
      (ellipseCausticRay a b O n α).2 = (ellipseCausticRay a b O n β).2 ∧
      (Dynamics.IsInflectionPoint (ellipseCausticRay a b O n) α ↔
        Dynamics.IsInflectionPoint (ellipseCausticRay a b O n) β) ∧
      Dynamics.causticProj (ellipseCausticRay a b O n) α =
        Dynamics.causticProj (ellipseCausticRay a b O n) β := by
  have h0 : ((α - β : ℝ) : Real.Angle) = 0 := by rw [Real.Angle.coe_sub, hαβ, sub_self]
  obtain ⟨k, hk⟩ := Real.Angle.coe_eq_zero_iff.mp h0
  rw [zsmul_eq_mul] at hk
  have hα : α = β + (k : ℝ) * (2 * Real.pi) := by linarith
  set c : ℝ := (k : ℝ) * (2 * Real.pi)
  let γ := ellipseCausticRay a b O n
  have hshift : ∀ t : ℝ, γ (t + c) = ((γ t).1 + c, (γ t).2) :=
    fun t ↦ ellipseCausticRay_add_int_mul_two_pi a b O n t k
  have hfst_d : ∀ t : ℝ, deriv (Prod.fst ∘ (γ ∘ fun x ↦ x + c)) t = deriv (Prod.fst ∘ γ) t := by
    intro t
    have hfun : Prod.fst ∘ (γ ∘ fun x ↦ x + c) = fun x ↦ (Prod.fst ∘ γ) x + c :=
      funext fun x ↦ by simp [Function.comp_apply, hshift]
    rw [hfun, deriv_add_const]
  have hsnd_eq : Prod.snd ∘ (γ ∘ fun x ↦ x + c) = Prod.snd ∘ γ :=
    funext fun x ↦ by simp [Function.comp_apply, hshift]
  have hfst_d2 : iteratedDeriv 2 (Prod.fst ∘ (γ ∘ fun x ↦ x + c)) β =
      iteratedDeriv 2 (Prod.fst ∘ γ) β := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
      funext hfst_d]
  have hW_eq : Dynamics.rayCurveWronskian (γ ∘ fun x ↦ x + c) β =
      Dynamics.rayCurveWronskian γ β := by
    rw [Dynamics.rayCurveWronskian_apply, Dynamics.rayCurveWronskian_apply, hfst_d β, hfst_d2,
      hsnd_eq]
    simp only [Function.comp_apply, hshift]
  have hW_comp : Dynamics.rayCurveWronskian (γ ∘ fun x ↦ x + c) β =
      Dynamics.rayCurveWronskian γ α := by
    have h1 := Dynamics.rayCurveWronskian_comp
      (ψ := fun x : ℝ ↦ x + c) (u₀ := β)
      ((analyticAt_ellipseCausticRay hb hba hO n (β + c)).contDiffAt)
      (contDiffAt_id.add contDiffAt_const)
    have hd1 : deriv (fun x : ℝ ↦ x + c) β = 1 := by
      simp
    rw [h1, hd1, one_pow, one_mul, hα]
  have hproj_comp : Dynamics.causticProj (γ ∘ fun x ↦ x + c) β = Dynamics.causticProj γ α := by
    have h1 := Dynamics.causticProj_comp
      (ψ := fun x : ℝ ↦ x + c) (u₀ := β)
      ((analyticAt_ellipseCausticRay hb hba hO n (β + c)).differentiableAt)
      (differentiableAt_id.add_const c)
    have hd1 : deriv (fun x : ℝ ↦ x + c) β = 1 := by
      simp
    rw [h1, hd1, one_smul, hα]
  have hproj_eq : Dynamics.causticProj (γ ∘ fun x ↦ x + c) β = Dynamics.causticProj γ β := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Dynamics.causticProj_zero, Function.comp_apply, hshift,
        hfst_d β, hsnd_eq, c, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    · simp only [Fin.mk_one, Fin.isValue, Dynamics.causticProj_one, Function.comp_apply, hshift,
        hfst_d β, hsnd_eq, c, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    · simp only [Fin.reduceFinMk, Dynamics.causticProj_two, hfst_d β]
  refine ⟨?_, ?_, ?_, hproj_comp.symm.trans hproj_eq⟩
  · change ((γ α).1 : Real.Angle) = ((γ β).1 : Real.Angle)
    rw [hα, hshift β, Real.Angle.coe_add]
    have hc0 : (c : Real.Angle) = 0 := Real.Angle.coe_eq_zero_iff.mpr ⟨k, by simp [c]⟩
    rw [hc0, add_zero]
  · change (γ α).2 = (γ β).2; rw [hα, hshift β]
  · rw [Dynamics.isInflectionPoint_iff_rayCurveWronskian_eq_zero
        (analyticAt_ellipseCausticRay hb hba hO n α).contDiffAt
        (deriv_ellipseCausticRay_ne_zero hb hba hO n α),
      Dynamics.isInflectionPoint_iff_rayCurveWronskian_eq_zero
        (analyticAt_ellipseCausticRay hb hba hO n β).contDiffAt
        (deriv_ellipseCausticRay_ne_zero hb hba hO n β),
      ← hW_comp, hW_eq]

/-- Injectivity of the reflected ray map on `Real.Angle`: distinct initial ray angles modulo $2\pi$
produce distinct reflected rays in `Real.Angle × ℝ`. -/
theorem ellipseCausticRay_angle_injective {a b : ℝ} (hb : 0 < b) (hba : b ≤ a)
    {O : EuclideanSpace ℝ (Fin 2)} (hO : O ∈ Dynamics.ellipseInterior a b) (n : ℕ)
    {α β : ℝ}
    (h : (((ellipseCausticRay a b O n α).1 : Real.Angle), (ellipseCausticRay a b O n α).2) =
      (((ellipseCausticRay a b O n β).1 : Real.Angle), (ellipseCausticRay a b O n β).2)) :
    (α : Real.Angle) = (β : Real.Angle) := by
  rw [Prod.mk.injEq] at h
  have h0 : (((ellipseCausticRay a b O n α).1 -
      (ellipseCausticRay a b O n β).1 : ℝ) : Real.Angle) = 0 := by
    rw [Real.Angle.coe_sub, h.1, sub_self]
  obtain ⟨k, hk⟩ := Real.Angle.coe_eq_zero_iff.mp h0
  rw [zsmul_eq_mul] at hk
  have h1 : (ellipseCausticRay a b O n α).1 =
      (ellipseCausticRay a b O n β).1 + (k : ℝ) * (2 * Real.pi) := by linarith
  have heq : ellipseCausticRay a b O n α =
      ellipseCausticRay a b O n (β + (k : ℝ) * (2 * Real.pi)) := by
    rw [ellipseCausticRay_add_int_mul_two_pi]
    exact Prod.ext h1 h.2
  have hinj := ((Dynamics.bijOn_ellipseBilliardMap (lt_of_lt_of_le hb hba) hb).iterate n).injOn
  have hpen_eq : Dynamics.rayPencilCurve O α =
      Dynamics.rayPencilCurve O (β + (k : ℝ) * (2 * Real.pi)) :=
    hinj (rayPencilCurve_mem_ellipsePhaseSpace hb hba hO α)
      (rayPencilCurve_mem_ellipsePhaseSpace hb hba hO (β + (k : ℝ) * (2 * Real.pi))) heq
  have hα_eq : α = β + (k : ℝ) * (2 * Real.pi) := congrArg Prod.fst hpen_eq
  rw [hα_eq, Real.Angle.coe_add]
  have hc0 : (((k : ℝ) * (2 * Real.pi) : ℝ) : Real.Angle) = 0 :=
    Real.Angle.coe_eq_zero_iff.mpr ⟨k, by simp⟩
  rw [hc0, add_zero]

private lemma nodup_reflected_of_nodup_angles {a b : ℝ} (hb : 0 < b) (hba : b ≤ a)
    {O : EuclideanSpace ℝ (Fin 2)} (hO : O ∈ Dynamics.ellipseInterior a b) (n : ℕ)
    {α₁ α₂ α₃ α₄ : ℝ}
    (hnd : [(α₁ : Real.Angle), (α₂ : Real.Angle), (α₃ : Real.Angle), (α₄ : Real.Angle)].Nodup) :
    let ray : ℝ → Real.Angle × ℝ := fun α ↦
      (((ellipseCausticRay a b O n α).1 : Real.Angle), (ellipseCausticRay a b O n α).2)
    [ray α₁, ray α₂, ray α₃, ray α₄].Nodup := by
  intro ray
  have hne : ∀ {x y : ℝ}, (x : Real.Angle) ≠ (y : Real.Angle) → ray x ≠ ray y :=
    fun hxy hr ↦ hxy (ellipseCausticRay_angle_injective hb hba hO n hr)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hnd ⊢
  exact ⟨⟨hne hnd.1.1, hne hnd.1.2.1, hne hnd.1.2.2⟩,
    ⟨hne hnd.2.1.1, hne hnd.2.1.2⟩, hne hnd.2.2⟩

private lemma angle_eq_zero_or_pi_of_sin_eq_zero {x : ℝ} (h : Real.sin x = 0) :
    (x : Real.Angle) = 0 ∨ (x : Real.Angle) = (Real.pi : Real.Angle) := by
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h
  rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
  · left
    rw [Real.Angle.coe_eq_zero_iff]
    refine ⟨m, ?_⟩
    rw [zsmul_eq_mul, ← hk]; push_cast; ring
  · right
    have hsub : ((x - Real.pi : ℝ) : Real.Angle) = 0 := by
      rw [Real.Angle.coe_eq_zero_iff]
      refine ⟨m, ?_⟩
      rw [zsmul_eq_mul, ← hk]; push_cast; ring
    rw [Real.Angle.coe_sub, sub_eq_zero] at hsub
    exact hsub

private lemma angle_eq_pi_div_two_or_neg_of_cos_eq_zero {x : ℝ} (h : Real.cos x = 0) :
    (x : Real.Angle) = ((Real.pi / 2 : ℝ) : Real.Angle) ∨
      (x : Real.Angle) = ((-(Real.pi / 2) : ℝ) : Real.Angle) := by
  have hs : Real.sin (x - Real.pi / 2) = 0 := by rw [Real.sin_sub_pi_div_two, h, neg_zero]
  rcases angle_eq_zero_or_pi_of_sin_eq_zero hs with h0 | hpi
  · left
    rw [Real.Angle.coe_sub, sub_eq_zero] at h0
    exact h0
  · right
    have hadd : ((x - Real.pi / 2 : ℝ) : Real.Angle) - (Real.pi : Real.Angle) = 0 := by
      rw [hpi, sub_self]
    rw [← Real.Angle.coe_sub] at hadd
    have h2 : ((x - (-(Real.pi / 2)) : ℝ) : Real.Angle) = 0 := by
      have : x - -(Real.pi / 2) = (x - Real.pi / 2 - Real.pi) + 2 * Real.pi := by ring
      rw [this, Real.Angle.coe_add, hadd, zero_add, Real.Angle.coe_two_pi]
    rwa [Real.Angle.coe_sub, sub_eq_zero] at h2

end PeriodicityAndInjectivity

/-! ### 2. Main Theorem 1 (`thm:one`) and Remark 2(a)–(c) -/

section TheoremOne

/-- Four confocal caustic cusps for elliptic billiards: for every ellipse $0 < b \le a$
(including the circular limit $b = a$), every non-focal interior point
$O \in \mathcal{E}_{a, b}^{\circ}$, and every $n \in \mathbb{N}$, there exist four initial rays
$\alpha_1, \alpha_2, \alpha_3, \alpha_4$ (pairwise distinct modulo $2\pi$, with pairwise distinct
reflected rays in phase space $\mathbb{R}/2\pi\mathbb{Z} \times \mathbb{R}$) such that:
1. The first two rays $\alpha_1, \alpha_2$ are tangent to the confocal ellipse $E = C_{\lambda_E}$
   through $O$, remain tangent to $E$ after $n$ reflections, yield inflection points of the $n$-th
   reflected ray curve `ellipseCausticRay a b O n`, and have projective caustic cusps lying on $E$
   at the exact tangency point `Dynamics.confocalTangencyProj a b lamE` whenever $\lambda_E < b^2$
   (and on the major axis $y = 0$ when $\lambda_E = b^2$).
2. The remaining two rays $\alpha_3, \alpha_4$ are tangent to the confocal hyperbola
   $H = C_{\lambda_H}$ through $O$, remain tangent to $H$ after $n$ reflections, yield inflection
   points of `ellipseCausticRay a b O n`, and have projective caustic cusps lying on $H$ at the
   exact tangency point `Dynamics.confocalTangencyProj a b lamH` whenever $b^2 < \lambda_H < a^2$
   (on the major axis $y = 0$ when $b < a$ and $\lambda_H = b^2$, on the minor axis $x = 0$ when
   $b < a$ and $\lambda_H = a^2$, and on the radial line through $O$ and the center when $b = a$).
-/
theorem theorem_one_ellipse_caustic_cusps {a b : ℝ} (hb : 0 < b) (hba : b ≤ a)
    {O : EuclideanSpace ℝ (Fin 2)} (hO : O ∈ Dynamics.ellipseInterior a b)
    (hnf : ¬ Dynamics.IsFocusOfEllipse a b O) (n : ℕ) :
    let lamE := Dynamics.confocalEllipseParam a b O
    let lamH := Dynamics.confocalHyperbolaParam a b O
    ∃ α₁ α₂ α₃ α₄ : ℝ,
      [(α₁ : Real.Angle), (α₂ : Real.Angle), (α₃ : Real.Angle), (α₄ : Real.Angle)].Nodup ∧
      [(((ellipseCausticRay a b O n α₁).1 : Real.Angle), (ellipseCausticRay a b O n α₁).2),
       (((ellipseCausticRay a b O n α₂).1 : Real.Angle), (ellipseCausticRay a b O n α₂).2),
       (((ellipseCausticRay a b O n α₃).1 : Real.Angle), (ellipseCausticRay a b O n α₃).2),
       (((ellipseCausticRay a b O n α₄).1 : Real.Angle), (ellipseCausticRay a b O n α₄).2)].Nodup ∧
      (∀ α ∈ ({α₁, α₂} : Set ℝ),
        let rₙ := ellipseCausticRay a b O n α
        let E := Dynamics.causticProj (ellipseCausticRay a b O n) α
        Dynamics.confocalParam a b (Dynamics.rayPencilCurve O α) = lamE ∧
        Dynamics.confocalParam a b rₙ = lamE ∧
        EuclideanGeometry.IsTangentToConic (Dynamics.confocalConicMatrix a b lamE)
          (Dynamics.orientedLineCovector rₙ) ∧
        Dynamics.IsInflectionPoint (ellipseCausticRay a b O n) α ∧
        EuclideanGeometry.IsOnConic (Dynamics.confocalConicMatrix a b lamE) E ∧
        (lamE < b ^ 2 → ∃ k : ℝ, k ≠ 0 ∧ E = k • Dynamics.confocalTangencyProj a b lamE rₙ) ∧
        (lamE = b ^ 2 → E 1 = 0)) ∧
      (∀ α ∈ ({α₃, α₄} : Set ℝ),
        let rₙ := ellipseCausticRay a b O n α
        let E := Dynamics.causticProj (ellipseCausticRay a b O n) α
        Dynamics.confocalParam a b (Dynamics.rayPencilCurve O α) = lamH ∧
        Dynamics.confocalParam a b rₙ = lamH ∧
        EuclideanGeometry.IsTangentToConic (Dynamics.confocalConicMatrix a b lamH)
          (Dynamics.orientedLineCovector rₙ) ∧
        Dynamics.IsInflectionPoint (ellipseCausticRay a b O n) α ∧
        EuclideanGeometry.IsOnConic (Dynamics.confocalConicMatrix a b lamH) E ∧
        (b ^ 2 < lamH → lamH < a ^ 2 →
          ∃ k : ℝ, k ≠ 0 ∧ E = k • Dynamics.confocalTangencyProj a b lamH rₙ) ∧
        (b < a → lamH = b ^ 2 → E 1 = 0) ∧
        (b < a → lamH = a ^ 2 → E 0 = 0) ∧
        (b = a → O 1 * E 0 - O 0 * E 1 = 0)) := by
  intro lamE lamH
  obtain ⟨αE, hdiag⟩ := Dynamics.exists_confocalParam_pencil_diag hb hba hnf
  have hdiag' : ∀ α : ℝ, Dynamics.confocalParam a b (Dynamics.rayPencilCurve O α) =
      lamE + (lamH - lamE) * Real.sin (α - αE) ^ 2 := fun α ↦ hdiag α
  have hlt_EH : lamE < lamH := Dynamics.confocalEllipseParam_lt_confocalHyperbolaParam hb hba hnf
  have hEle : lamE ≤ b ^ 2 := Dynamics.confocalEllipseParam_le_sq_b hb hba O
  have hbH : b ^ 2 ≤ lamH := Dynamics.sq_b_le_confocalHyperbolaParam hb hba O
  have hHle : lamH ≤ a ^ 2 := Dynamics.confocalHyperbolaParam_le_sq_a hb hba O
  refine ⟨αE, αE + Real.pi, αE + Real.pi / 2, αE - Real.pi / 2,
    circleCuspAngles_pairwise_ne αE,
    nodup_reflected_of_nodup_angles hb hba hO n (circleCuspAngles_pairwise_ne αE),
    ?_, ?_⟩
  · -- Confocal ellipse pair {αE, αE + π}
    intro α hα rₙ E
    obtain ⟨_, htangE⟩ := lemma_tang_ellipse hb hba hdiag'
    obtain ⟨hlam0, hd0, hcurvE⟩ := htangE α hα
    have hlam_n : Dynamics.confocalParam a b rₙ = lamE := by
      dsimp only [rₙ]; rw [confocalParam_ellipseCausticRay hb hba hO n α, hlam0]
    have htan_n : EuclideanGeometry.IsTangentToConic (Dynamics.confocalConicMatrix a b lamE)
        (Dynamics.orientedLineCovector rₙ) := by
      rw [Dynamics.orientedLineCovector_def, Dynamics.isTangentToConic_confocalConicMatrix_iff,
        hlam_n, sub_self, mul_zero]
    rcases lt_or_eq_of_le hEle with hElt | hEeq
    · obtain ⟨hinf, _, hon, hproj⟩ := case_one_two_confocal_inflection hb hba (by nlinarith)
        hElt.ne hO n hlam0 hd0 (hcurvE hElt)
      exact ⟨hlam0, hlam_n, htan_n, hinf, hon, fun _ ↦ hproj, fun heq ↦ absurd heq hElt.ne⟩
    · have hO1 : O 1 = 0 := ((Dynamics.confocalEllipseParam_eq_sq_b_iff hb hba O).mp hEeq).1
      have h0 : lamE + (lamH - lamE) * Real.sin (0 - αE) ^ 2 = lamE := by
        rw [← hdiag' 0, Dynamics.rayPencilCurve_def, Dynamics.confocalParam_apply]
        simp [hO1, hEeq]
      have hsinE : Real.sin αE = 0 := by
        have hsq : Real.sin (0 - αE) ^ 2 = 0 := by nlinarith
        have := sq_eq_zero_iff.mp hsq
        simpa using this
      have hsinα : Real.sin α = 0 := by
        rcases hα with rfl | rfl
        · exact hsinE
        · rw [Real.sin_add_pi, hsinE, neg_zero]
      rcases angle_eq_zero_or_pi_of_sin_eq_zero hsinα with hα0 | hαpi
      · obtain ⟨_, _, hinf_iff, hproj_eq⟩ :=
          isInflectionPoint_and_causticProj_of_angle_eq hb hba hO n hα0
        obtain ⟨hinf0, hmaj, _⟩ :=
          case_three_axis_inflection hb hba hO n (Or.inl ⟨hO1, Or.inl rfl⟩)
        obtain ⟨hE1, hon⟩ := hmaj hO1 (Or.inl rfl)
        exact ⟨hlam0, hlam_n, htan_n, hinf_iff.mpr hinf0,
          by dsimp only [E]; rw [hproj_eq, hEeq]; exact hon,
          fun hlt ↦ absurd hEeq hlt.ne, fun _ ↦ by dsimp only [E]; rw [hproj_eq]; exact hE1⟩
      · obtain ⟨_, _, hinf_iff, hproj_eq⟩ :=
          isInflectionPoint_and_causticProj_of_angle_eq hb hba hO n hαpi
        obtain ⟨hinf0, hmaj, _⟩ :=
          case_three_axis_inflection hb hba hO n (Or.inl ⟨hO1, Or.inr rfl⟩)
        obtain ⟨hE1, hon⟩ := hmaj hO1 (Or.inr rfl)
        exact ⟨hlam0, hlam_n, htan_n, hinf_iff.mpr hinf0,
          by dsimp only [E]; rw [hproj_eq, hEeq]; exact hon,
          fun hlt ↦ absurd hEeq hlt.ne, fun _ ↦ by dsimp only [E]; rw [hproj_eq]; exact hE1⟩
  · -- Confocal hyperbola pair {αE + π/2, αE - π/2}
    intro α hα rₙ E
    have hα_shift : ∃ β ∈ ({αE + Real.pi / 2, αE + Real.pi / 2 + Real.pi} : Set ℝ),
        (α : Real.Angle) = (β : Real.Angle) := by
      rcases hα with rfl | rfl
      · exact ⟨αE + Real.pi / 2, Or.inl rfl, rfl⟩
      · refine ⟨αE + Real.pi / 2 + Real.pi, Or.inr rfl, ?_⟩
        rw [show αE + Real.pi / 2 + Real.pi = (αE - Real.pi / 2) + 2 * Real.pi by ring,
          Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]
    obtain ⟨β, hβmem, hαβ⟩ := hα_shift
    obtain ⟨_, htangH⟩ := lemma_tang_hyperbola hdiag'
    obtain ⟨hlamβ, hdβ, hcurvH⟩ := htangH β hβmem
    have hlam0 : Dynamics.confocalParam a b (Dynamics.rayPencilCurve O α) = lamH := by
      have h0 : ((α - β : ℝ) : Real.Angle) = 0 := by rw [Real.Angle.coe_sub, hαβ, sub_self]
      obtain ⟨k, hk⟩ := Real.Angle.coe_eq_zero_iff.mp h0
      rw [zsmul_eq_mul] at hk
      have hαeq : α = β + (k : ℝ) * (2 * Real.pi) := by linarith
      rw [hαeq, Dynamics.rayPencilCurve_def, Dynamics.confocalParam_apply,
        Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
      exact hlamβ
    have hlam_n : Dynamics.confocalParam a b rₙ = lamH := by
      dsimp only [rₙ]; rw [confocalParam_ellipseCausticRay hb hba hO n α, hlam0]
    have htan_n : EuclideanGeometry.IsTangentToConic (Dynamics.confocalConicMatrix a b lamH)
        (Dynamics.orientedLineCovector rₙ) := by
      rw [Dynamics.orientedLineCovector_def, Dynamics.isTangentToConic_confocalConicMatrix_iff,
        hlam_n, sub_self, mul_zero]
    rcases eq_or_lt_of_le hba with rfl | hba_lt
    · -- Circle case b = a (Remark 2(b))
      have hO0 : O ≠ 0 := fun h ↦ hnf ((Dynamics.isFocusOfEllipse_circle_iff b O).mpr h)
      obtain ⟨θ, hθ0, hθ1⟩ := exists_polar_of_ne_zero hO0
      have hH_circ : lamH = b ^ 2 := Dynamics.confocalHyperbolaParam_circle b O
      have hconic_triv : EuclideanGeometry.IsOnConic (Dynamics.confocalConicMatrix b b lamH) E := by
        rw [EuclideanGeometry.isOnConic_iff, Dynamics.confocalConicMatrix_def, hH_circ]
        simp [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three]
      have hsin_rad : Real.sin (α - θ) = 0 := by
        have h1 : lamH = b ^ 2 - (‖O‖ * Real.sin (α - θ)) ^ 2 := by
          rw [← hlam0, Dynamics.confocalParam_circle]
          have hO' : O = WithLp.toLp 2 ![‖O‖ * Real.cos θ, ‖O‖ * Real.sin θ] := by
            ext i; fin_cases i <;> simp [hθ0, hθ1]
          conv_lhs => rw [hO', Dynamics.rayPencilCurve_polar]
        have hsq : (‖O‖ * Real.sin (α - θ)) ^ 2 = 0 := by linarith
        exact (mul_eq_zero.mp (sq_eq_zero_iff.mp hsq)).resolve_left (norm_ne_zero_iff.mpr hO0)
      have hα_rad : (α : Real.Angle) = (θ : Real.Angle) ∨
          (α : Real.Angle) = ((θ + Real.pi : ℝ) : Real.Angle) := by
        rcases angle_eq_zero_or_pi_of_sin_eq_zero hsin_rad with h0 | hpi
        · left; rwa [Real.Angle.coe_sub, sub_eq_zero] at h0
        · right
          rw [Real.Angle.coe_sub] at hpi
          rw [Real.Angle.coe_add, ← hpi, add_sub_cancel]
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · have hproj_O : E = EuclideanGeometry.affineToProj O := by
          dsimp only [E]
          have hfst1 : deriv (Prod.fst ∘ ellipseCausticRay b b O 0) α = 1 := deriv_id α
          rw [Dynamics.causticProj_eq_smul_affineToProj (by rw [hfst1]; exact one_ne_zero),
            hfst1, one_smul]
          exact congrArg EuclideanGeometry.affineToProj (Dynamics.causticAffine_rayPencilCurve O α)
        refine ⟨hlam0, hlam_n, htan_n, Dynamics.isInflectionPoint_rayPencilCurve O α,
          hconic_triv, fun hlt _ ↦ absurd hH_circ hlt.ne', fun hlt _ ↦ absurd rfl hlt.ne,
          fun hlt _ ↦ absurd rfl hlt.ne, fun _ ↦ ?_⟩
        rw [hproj_O, EuclideanGeometry.affineToProj_zero, EuclideanGeometry.affineToProj_one]; ring
      · have hinf_c : Dynamics.IsInflectionPoint (ellipseCausticRay b b O n) α := by
          change Dynamics.IsInflectionPoint (circleCausticRay b O n) α
          rw [isInflectionPoint_circleCausticRay_iff hb hO hO0 hn_pos hθ0 hθ1 α]
          rcases hα_rad with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        have hrad_line : O 1 * E 0 - O 0 * E 1 = 0 := by
          obtain ⟨⟨hl1, _, _⟩, ⟨hl2, _, _⟩, _, _⟩ :=
            circleCaustic_cusp_locations hb hO hO0 hn_pos hθ0 hθ1
          dsimp only [E]
          rcases hα_rad with h | h
          · rw [(isInflectionPoint_and_causticProj_of_angle_eq hb le_rfl hO n h).2.2.2]
            exact hl1
          · rw [(isInflectionPoint_and_causticProj_of_angle_eq hb le_rfl hO n h).2.2.2]
            exact hl2
        exact ⟨hlam0, hlam_n, htan_n, hinf_c, hconic_triv, fun hlt _ ↦ absurd hH_circ hlt.ne',
          fun hlt _ ↦ absurd rfl hlt.ne, fun hlt _ ↦ absurd rfl hlt.ne, fun _ ↦ hrad_line⟩
    · -- Genuine ellipse case b < a
      rcases lt_or_eq_of_le hbH with hbH_lt | hHb
      · rcases lt_or_eq_of_le hHle with hHa_lt | hHa
        · -- Non-singular confocal hyperbola b^2 < lamH < a^2 (Case 2)
          obtain ⟨hinfβ, _, honβ, k, hk_ne, hprojβ⟩ := case_one_two_confocal_inflection hb hba
            hHa_lt.ne hbH_lt.ne' hO n hlamβ hdβ (hcurvH hbH_lt hHa_lt)
          obtain ⟨h1, h2, hinf_iff, hproj_eq⟩ :=
            isInflectionPoint_and_causticProj_of_angle_eq hb hba hO n hαβ
          have htang_eq : Dynamics.confocalTangencyProj a b lamH rₙ =
              Dynamics.confocalTangencyProj a b lamH (ellipseCausticRay a b O n β) := by
            have hcos : Real.cos rₙ.1 = Real.cos (ellipseCausticRay a b O n β).1 := by
              rw [← Real.Angle.cos_coe, h1, Real.Angle.cos_coe]
            have hsin : Real.sin rₙ.1 = Real.sin (ellipseCausticRay a b O n β).1 := by
              rw [← Real.Angle.sin_coe, h1, Real.Angle.sin_coe]
            ext i; fin_cases i
            · simp [Dynamics.confocalTangencyProj_zero, hsin]
            · simp [Dynamics.confocalTangencyProj_one, hcos]
            · simp [Dynamics.confocalTangencyProj_two, rₙ, h2]
          exact ⟨hlam0, hlam_n, htan_n, hinf_iff.mpr hinfβ,
            by dsimp only [E]; rw [hproj_eq]; exact honβ,
            fun _ _ ↦ ⟨k, hk_ne, by dsimp only [E]; rw [hproj_eq, hprojβ, htang_eq]⟩,
            fun _ heq ↦ absurd heq hbH_lt.ne', fun _ heq ↦ absurd heq hHa_lt.ne,
            fun heq ↦ absurd heq hba_lt.ne⟩
        · -- Minor axis degeneration lamH = a^2 (Case 3)
          have hO0 : O 0 = 0 := (Dynamics.confocalHyperbolaParam_eq_sq_a_iff hb hba_lt O).mp hHa
          have hcosα : Real.cos α = 0 := by
            have h1 : lamH = a ^ 2 * Real.sin α ^ 2 + (b ^ 2 - O 1 ^ 2) * Real.cos α ^ 2 := by
              rw [← hlam0, Dynamics.rayPencilCurve_def, Dynamics.confocalParam_pencil, hO0]
              ring
            have hsc := Real.sin_sq_add_cos_sq α
            have hdiff : (a ^ 2 - b ^ 2 + O 1 ^ 2) * Real.cos α ^ 2 = 0 := by
              linear_combination h1 - hHa + a ^ 2 * hsc
            have hpos : 0 < a ^ 2 - b ^ 2 + O 1 ^ 2 := by nlinarith [sq_nonneg (O 1)]
            exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hdiff).resolve_left hpos.ne')
          rcases angle_eq_pi_div_two_or_neg_of_cos_eq_zero hcosα with hαp | hαm
          · obtain ⟨_, _, hinf_iff, hproj_eq⟩ :=
              isInflectionPoint_and_causticProj_of_angle_eq hb hba hO n hαp
            obtain ⟨hinf0, _, hmin⟩ :=
              case_three_axis_inflection hb hba hO n (Or.inr ⟨hO0, Or.inl rfl⟩)
            obtain ⟨hE0, hon⟩ := hmin hO0 (Or.inl rfl)
            exact ⟨hlam0, hlam_n, htan_n, hinf_iff.mpr hinf0,
              by dsimp only [E]; rw [hproj_eq, hHa]; exact hon,
              fun _ hlt ↦ absurd hHa hlt.ne, fun _ heq ↦ absurd (hHa.symm.trans heq) (by nlinarith),
              fun _ _ ↦ by dsimp only [E]; rw [hproj_eq]; exact hE0,
              fun heq ↦ absurd heq hba_lt.ne⟩
          · obtain ⟨_, _, hinf_iff, hproj_eq⟩ :=
              isInflectionPoint_and_causticProj_of_angle_eq hb hba hO n hαm
            obtain ⟨hinf0, _, hmin⟩ :=
              case_three_axis_inflection hb hba hO n (Or.inr ⟨hO0, Or.inr rfl⟩)
            obtain ⟨hE0, hon⟩ := hmin hO0 (Or.inr rfl)
            exact ⟨hlam0, hlam_n, htan_n, hinf_iff.mpr hinf0,
              by dsimp only [E]; rw [hproj_eq, hHa]; exact hon,
              fun _ hlt ↦ absurd hHa hlt.ne, fun _ heq ↦ absurd (hHa.symm.trans heq) (by nlinarith),
              fun _ _ ↦ by dsimp only [E]; rw [hproj_eq]; exact hE0,
              fun heq ↦ absurd heq hba_lt.ne⟩
      · -- Major axis outside focal segment lamH = b^2 (Case 3)
        have hHb' : lamH = b ^ 2 := hHb.symm
        obtain ⟨hO1, hO0_ge⟩ := (Dynamics.confocalHyperbolaParam_eq_sq_b_iff hb hba_lt O).mp hHb'
        have hO0_gt : a ^ 2 - b ^ 2 < O 0 ^ 2 := lt_of_le_of_ne hO0_ge fun heq ↦
          hnf ⟨hO1, heq.symm⟩
        have hsinα : Real.sin α = 0 := by
          have h1 : lamH = (a ^ 2 - O 0 ^ 2) * Real.sin α ^ 2 + b ^ 2 * Real.cos α ^ 2 := by
            rw [← hlam0, Dynamics.rayPencilCurve_def, Dynamics.confocalParam_pencil, hO1]
            ring
          have hsc := Real.sin_sq_add_cos_sq α
          have hdiff : (O 0 ^ 2 - (a ^ 2 - b ^ 2)) * Real.sin α ^ 2 = 0 := by
            linear_combination h1 - hHb' + b ^ 2 * hsc
          exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hdiff).resolve_left (sub_pos.mpr hO0_gt).ne')
        rcases angle_eq_zero_or_pi_of_sin_eq_zero hsinα with hα0 | hαpi
        · obtain ⟨_, _, hinf_iff, hproj_eq⟩ :=
            isInflectionPoint_and_causticProj_of_angle_eq hb hba hO n hα0
          obtain ⟨hinf0, hmaj, _⟩ :=
            case_three_axis_inflection hb hba hO n (Or.inl ⟨hO1, Or.inl rfl⟩)
          obtain ⟨hE1, hon⟩ := hmaj hO1 (Or.inl rfl)
          exact ⟨hlam0, hlam_n, htan_n, hinf_iff.mpr hinf0,
            by dsimp only [E]; rw [hproj_eq, hHb']; exact hon,
            fun hlt _ ↦ absurd hHb' hlt.ne', fun _ _ ↦ by dsimp only [E]; rw [hproj_eq]; exact hE1,
            fun _ heq ↦ absurd (hHb'.symm.trans heq) (by nlinarith),
            fun heq ↦ absurd heq hba_lt.ne⟩
        · obtain ⟨_, _, hinf_iff, hproj_eq⟩ :=
            isInflectionPoint_and_causticProj_of_angle_eq hb hba hO n hαpi
          obtain ⟨hinf0, hmaj, _⟩ :=
            case_three_axis_inflection hb hba hO n (Or.inl ⟨hO1, Or.inr rfl⟩)
          obtain ⟨hE1, hon⟩ := hmaj hO1 (Or.inr rfl)
          exact ⟨hlam0, hlam_n, htan_n, hinf_iff.mpr hinf0,
            by dsimp only [E]; rw [hproj_eq, hHb']; exact hon,
            fun hlt _ ↦ absurd hHb' hlt.ne', fun _ _ ↦ by dsimp only [E]; rw [hproj_eq]; exact hE1,
            fun _ heq ↦ absurd (hHb'.symm.trans heq) (by nlinarith),
            fun heq ↦ absurd heq hba_lt.ne⟩

private lemma causticAffine_of_causticProj_smul_major {γ : ℝ → ℝ × ℝ} {s c u₀ u₁ : ℝ}
    (hc : c ≠ 0) (hu₁ : u₁ ≠ 0)
    (hproj : Dynamics.causticProj γ s = c • ![u₀, 0, u₁]) :
    Dynamics.causticAffine γ s = WithLp.toLp 2 ![u₀ / u₁, 0] := by
  have hfst : deriv (Prod.fst ∘ γ) s = c * u₁ := by
    simpa [Dynamics.causticProj_two] using congrFun hproj 2
  have hfst_ne : deriv (Prod.fst ∘ γ) s ≠ 0 := by rw [hfst]; exact mul_ne_zero hc hu₁
  have haff := Dynamics.causticProj_eq_smul_affineToProj hfst_ne
  rw [hproj, hfst] at haff
  ext i; fin_cases i
  · have h0 := congrFun haff 0
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      EuclideanGeometry.affineToProj_zero] at h0
    change Dynamics.causticAffine γ s 0 = u₀ / u₁
    rw [eq_div_iff hu₁]; apply mul_left_cancel₀ hc; linear_combination -h0
  · have h1 := congrFun haff 1
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero,
      EuclideanGeometry.affineToProj_one, mul_zero] at h1
    change Dynamics.causticAffine γ s 1 = 0
    exact (mul_eq_zero.mp h1.symm).resolve_left (mul_ne_zero hc hu₁)

private lemma causticAffine_of_causticProj_smul_minor {γ : ℝ → ℝ × ℝ} {s c u₀ u₁ : ℝ}
    (hc : c ≠ 0) (hu₁ : u₁ ≠ 0)
    (hproj : Dynamics.causticProj γ s = c • ![0, u₀, u₁]) :
    Dynamics.causticAffine γ s = WithLp.toLp 2 ![0, u₀ / u₁] := by
  have hfst : deriv (Prod.fst ∘ γ) s = c * u₁ := by
    simpa [Dynamics.causticProj_two] using congrFun hproj 2
  have hfst_ne : deriv (Prod.fst ∘ γ) s ≠ 0 := by rw [hfst]; exact mul_ne_zero hc hu₁
  have haff := Dynamics.causticProj_eq_smul_affineToProj hfst_ne
  rw [hproj, hfst] at haff
  ext i; fin_cases i
  · have h0 := congrFun haff 0
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      EuclideanGeometry.affineToProj_zero, mul_zero] at h0
    change Dynamics.causticAffine γ s 0 = 0
    exact (mul_eq_zero.mp h0.symm).resolve_left (mul_ne_zero hc hu₁)
  · have h1 := congrFun haff 1
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero,
      EuclideanGeometry.affineToProj_one] at h1
    change Dynamics.causticAffine γ s 1 = u₀ / u₁
    rw [eq_div_iff hu₁]; apply mul_left_cancel₀ hc; linear_combination -h1

/-- Axial cusp coordinates via the mirror-equation Möbius recurrences: when $O$ lies on the major
axis ($O = (x_0, 0)$) or minor axis ($O = (0, y_0)$) inside $\mathcal{E}_{a, b}^{\circ}$, the two
axial rays yield inflection points of `ellipseCausticRay a b O n` whose affine caustic points
(whenever finite) equal `(majorAxisCuspCoord a b x₀ n, 0)`, `(majorAxisCuspNegCoord a b x₀ n, 0)`
on the major axis and `(0, minorAxisCuspCoord a b y₀ n)`, `(0, minorAxisCuspNegCoord a b y₀ n)`
on the minor axis. -/
theorem remark_2a_axial_cusp_coords {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) (n : ℕ) :
    (∀ x₀ : ℝ, WithLp.toLp 2 ![x₀, 0] ∈ Dynamics.ellipseInterior a b →
      let O : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₀, 0]
      Dynamics.IsInflectionPoint (ellipseCausticRay a b O n) 0 ∧
      Dynamics.IsInflectionPoint (ellipseCausticRay a b O n) Real.pi ∧
      (majorAxisCuspProj a b x₀ n 1 ≠ 0 →
        Dynamics.causticAffine (ellipseCausticRay a b O n) 0 =
          WithLp.toLp 2 ![majorAxisCuspCoord a b x₀ n, 0]) ∧
      (majorAxisCuspNegProj a b x₀ n 1 ≠ 0 →
        Dynamics.causticAffine (ellipseCausticRay a b O n) Real.pi =
          WithLp.toLp 2 ![majorAxisCuspNegCoord a b x₀ n, 0])) ∧
    (∀ y₀ : ℝ, WithLp.toLp 2 ![0, y₀] ∈ Dynamics.ellipseInterior a b →
      let O : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, y₀]
      Dynamics.IsInflectionPoint (ellipseCausticRay a b O n) (Real.pi / 2) ∧
      Dynamics.IsInflectionPoint (ellipseCausticRay a b O n) (-(Real.pi / 2)) ∧
      (minorAxisCuspProj a b y₀ n 1 ≠ 0 →
        Dynamics.causticAffine (ellipseCausticRay a b O n) (Real.pi / 2) =
          WithLp.toLp 2 ![0, minorAxisCuspCoord a b y₀ n]) ∧
      (minorAxisCuspNegProj a b y₀ n 1 ≠ 0 →
        Dynamics.causticAffine (ellipseCausticRay a b O n) (-(Real.pi / 2)) =
          WithLp.toLp 2 ![0, minorAxisCuspNegCoord a b y₀ n])) := by
  have ha := lt_of_lt_of_le hb hba
  have hb_fac : ((b ^ 2)⁻¹ : ℝ) ^ n ≠ 0 := pow_ne_zero n (inv_ne_zero (pow_ne_zero 2 hb.ne'))
  have ha_fac : (-(a ^ 2)⁻¹ : ℝ) ^ n ≠ 0 :=
    pow_ne_zero n (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 ha.ne')))
  refine ⟨fun x₀ hO ↦ ?_, fun y₀ hO ↦ ?_⟩
  · exact ⟨(case_three_axis_inflection hb hba hO n (Or.inl ⟨rfl, Or.inl rfl⟩)).1,
      (case_three_axis_inflection hb hba hO n (Or.inl ⟨rfl, Or.inr rfl⟩)).1,
      fun hden ↦ causticAffine_of_causticProj_smul_major hb_fac hden
        (causticProj_ellipseCausticRay_zero ha hb x₀ n).2,
      fun hden ↦ causticAffine_of_causticProj_smul_major hb_fac hden
        (causticProj_ellipseCausticRay_pi ha hb x₀ n).2⟩
  · exact ⟨(case_three_axis_inflection hb hba hO n (Or.inr ⟨rfl, Or.inl rfl⟩)).1,
      (case_three_axis_inflection hb hba hO n (Or.inr ⟨rfl, Or.inr rfl⟩)).1,
      fun hden ↦ causticAffine_of_causticProj_smul_minor ha_fac hden
        (causticProj_ellipseCausticRay_pi_div_two ha hb y₀ n).2,
      fun hden ↦ causticAffine_of_causticProj_smul_minor ha_fac hden
        (causticProj_ellipseCausticRay_neg_pi_div_two ha hb y₀ n).2⟩

/-- Focal caustic degeneration: if $O$ is a focus of the ellipse ($0 < b \le a$), then every $n$-th
reflected ray passes through $(-1)^n O$ (the same focus for even $n$ and the opposite focus for odd
$n$), the angular derivative never vanishes, and the $n$-th affine caustic degenerates to the
constant point $(-1)^n O$. -/
theorem remark_2c_focus_caustic {a b : ℝ} (hb : 0 < b) (hba : b ≤ a)
    {O : EuclideanSpace ℝ (Fin 2)} (hfoc : Dynamics.IsFocusOfEllipse a b O) (n : ℕ) (α : ℝ) :
    let Fₙ : EuclideanSpace ℝ (Fin 2) := ((-1 : ℝ) ^ n) • O
    Dynamics.IsIncidentToRay (ellipseCausticRay a b O n α) Fₙ ∧
      deriv (Prod.fst ∘ ellipseCausticRay a b O n) α ≠ 0 ∧
      Dynamics.causticAffine (ellipseCausticRay a b O n) α = Fₙ ∧
      Dynamics.causticProj (ellipseCausticRay a b O n) α =
        deriv (Prod.fst ∘ ellipseCausticRay a b O n) α • EuclideanGeometry.affineToProj Fₙ := by
  intro Fₙ
  have hO_int : O ∈ Dynamics.ellipseInterior a b := by
    rw [Dynamics.mem_ellipseInterior_iff, hfoc.1, hfoc.2]
    have ha : 0 < a := lt_of_lt_of_le hb hba
    have h1 : (a ^ 2 - b ^ 2) / a ^ 2 < 1 := by
      rw [div_lt_one (sq_pos_of_pos ha)]; nlinarith [sq_pos_of_pos hb]
    simpa using h1
  have hO_eq : O 0 = Real.sqrt (a ^ 2 - b ^ 2) ∨ O 0 = -Real.sqrt (a ^ 2 - b ^ 2) := by
    have hsq : O 0 ^ 2 = Real.sqrt (a ^ 2 - b ^ 2) ^ 2 := by
      rw [hfoc.2, Real.sq_sqrt (by nlinarith)]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  have hray_snd : ∀ (k : ℕ) (t : ℝ),
      (ellipseCausticRay a b O k t).2 =
        ((-1 : ℝ) ^ k * O 0) * Real.sin (ellipseCausticRay a b O k t).1 := by
    intro k t
    induction k with
    | zero => simp [Dynamics.rayPencilCurve_snd, hfoc.1]
    | succ m ih =>
      rw [ellipseCausticRay_succ]
      have hpair : ellipseCausticRay a b O m t =
          ((ellipseCausticRay a b O m t).1,
            ((-1 : ℝ) ^ m * O 0) * Real.sin (ellipseCausticRay a b O m t).1) :=
        Prod.ext rfl ih
      rw [hpair]
      set θ := (ellipseCausticRay a b O m t).1
      rcases Nat.even_or_odd m with ⟨j, hj⟩ | ⟨j, hj⟩
      · have hpow : (-1 : ℝ) ^ m = 1 := by rw [hj, ← two_mul, pow_mul]; norm_num
        rw [pow_succ, hpow, one_mul]
        rcases hO_eq with hpos | hneg
        · rw [hpos, Dynamics.ellipseBilliardMap_focus_pos hb hba θ]; ring
        · rw [hneg, Dynamics.ellipseBilliardMap_focus_neg hb hba θ]; ring
      · have hpow : (-1 : ℝ) ^ m = -1 := by rw [hj, pow_add, pow_mul]; norm_num
        rw [pow_succ, hpow]
        rcases hO_eq with hpos | hneg
        · rw [hpos, show -1 * Real.sqrt (a ^ 2 - b ^ 2) = -Real.sqrt (a ^ 2 - b ^ 2) by ring,
            Dynamics.ellipseBilliardMap_focus_neg hb hba θ]; ring
        · rw [hneg, show -1 * -Real.sqrt (a ^ 2 - b ^ 2) = Real.sqrt (a ^ 2 - b ^ 2) by ring,
            Dynamics.ellipseBilliardMap_focus_pos hb hba θ]; ring
  have hcomp_eq : ellipseCausticRay a b O n =
      Dynamics.rayPencilCurve Fₙ ∘ (Prod.fst ∘ ellipseCausticRay a b O n) := by
    funext t
    refine Prod.ext rfl ?_
    simp only [Function.comp_apply, Dynamics.rayPencilCurve_snd, Fₙ, PiLp.smul_apply, smul_eq_mul,
      hfoc.1, mul_zero, zero_mul, sub_zero]
    exact hray_snd n t
  have hinc : Dynamics.IsIncidentToRay (ellipseCausticRay a b O n α) Fₙ := by
    rw [hcomp_eq]; exact Dynamics.isIncidentToRay_rayPencilCurve Fₙ _
  have hf_diff : DifferentiableAt ℝ (Prod.fst ∘ ellipseCausticRay a b O n) α :=
    differentiableAt_fst.comp α (analyticAt_ellipseCausticRay hb hba hO_int n α).differentiableAt
  have hfst_ne : deriv (Prod.fst ∘ ellipseCausticRay a b O n) α ≠ 0 := by
    intro h0
    have hd : deriv (ellipseCausticRay a b O n) α = 0 := by
      rw [hcomp_eq,
        (((Dynamics.analyticAt_rayPencilCurve Fₙ _).differentiableAt.hasDerivAt).scomp α
          hf_diff.hasDerivAt).deriv, h0, zero_smul]
    exact deriv_ellipseCausticRay_ne_zero hb hba hO_int n α hd
  have haff : Dynamics.causticAffine (ellipseCausticRay a b O n) α = Fₙ := by
    rw [hcomp_eq, Dynamics.causticAffine_comp
      (Dynamics.analyticAt_rayPencilCurve Fₙ _).differentiableAt hf_diff hfst_ne,
      Dynamics.causticAffine_rayPencilCurve]
  refine ⟨hinc, hfst_ne, haff, ?_⟩
  rw [Dynamics.causticProj_eq_smul_affineToProj hfst_ne, haff]

end TheoremOne

/-! ### 3. Concrete intended-domain witnesses and Case-1 erratum disproof -/

section WitnessesAndErrata

private lemma confocal_ellipse_5_3_point_witness :
    let O : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    O ∈ Dynamics.ellipseInterior 5 3 ∧ ¬ Dynamics.IsFocusOfEllipse 5 3 O ∧
      0 < Dynamics.confocalEllipseParam 5 3 O ∧ Dynamics.confocalEllipseParam 5 3 O < 9 ∧
      9 < Dynamics.confocalHyperbolaParam 5 3 O ∧ Dynamics.confocalHyperbolaParam 5 3 O < 25 := by
  intro O
  have h3 : (0 : ℝ) < 3 := by norm_num
  have h35 : (3 : ℝ) < 5 := by norm_num
  have hO : O ∈ Dynamics.ellipseInterior 5 3 := by
    rw [Dynamics.mem_ellipseInterior_iff]; norm_num [O]
  have hnf : ¬ Dynamics.IsFocusOfEllipse 5 3 O := by
    rw [Dynamics.isFocusOfEllipse_iff]; norm_num [O]
  have hE0 : 0 < Dynamics.confocalEllipseParam 5 3 O :=
    Dynamics.confocalEllipseParam_pos h3 h35.le hO
  have hE_le : Dynamics.confocalEllipseParam 5 3 O ≤ 3 ^ 2 :=
    Dynamics.confocalEllipseParam_le_sq_b h3 h35.le O
  have hE_ne : Dynamics.confocalEllipseParam 5 3 O ≠ 3 ^ 2 := by
    rw [ne_eq, Dynamics.confocalEllipseParam_eq_sq_b_iff h3 h35.le O]; norm_num [O]
  have hE9 : Dynamics.confocalEllipseParam 5 3 O < 9 := by
    have hlt := lt_of_le_of_ne hE_le hE_ne; linarith
  have hH_ge : 3 ^ 2 ≤ Dynamics.confocalHyperbolaParam 5 3 O :=
    Dynamics.sq_b_le_confocalHyperbolaParam h3 h35.le O
  have hH_ne9 : Dynamics.confocalHyperbolaParam 5 3 O ≠ 3 ^ 2 := by
    rw [ne_eq, Dynamics.confocalHyperbolaParam_eq_sq_b_iff h3 h35 O]; norm_num [O]
  have h9H : 9 < Dynamics.confocalHyperbolaParam 5 3 O := by
    have hlt := lt_of_le_of_ne hH_ge hH_ne9.symm; linarith
  have hH_le : Dynamics.confocalHyperbolaParam 5 3 O ≤ 5 ^ 2 :=
    Dynamics.confocalHyperbolaParam_le_sq_a h3 h35.le O
  have hH_ne25 : Dynamics.confocalHyperbolaParam 5 3 O ≠ 5 ^ 2 := by
    rw [ne_eq, Dynamics.confocalHyperbolaParam_eq_sq_a_iff h3 h35 O]; norm_num [O]
  have hH25 : Dynamics.confocalHyperbolaParam 5 3 O < 25 := by
    have hlt := lt_of_le_of_ne hH_le hH_ne25; linarith
  exact ⟨hO, hnf, hE0, hE9, h9H, hH25⟩

/-- Concrete generic witness on the $(5, 3)$ ellipse with non-axial source $O = (2, 1)$: both
confocal conics are non-degenerate ($0 < \lambda_E < 9 < \lambda_H < 25$), and for every
$n \in \mathbb{N}$ all four confocal cusps are exact tangency points on $E$ and $H$. -/
theorem theorem_one_5_3_witness (n : ℕ) :
    let O : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    O ∈ Dynamics.ellipseInterior 5 3 ∧ ¬ Dynamics.IsFocusOfEllipse 5 3 O ∧
      0 < Dynamics.confocalEllipseParam 5 3 O ∧ Dynamics.confocalEllipseParam 5 3 O < 9 ∧
      9 < Dynamics.confocalHyperbolaParam 5 3 O ∧ Dynamics.confocalHyperbolaParam 5 3 O < 25 ∧
      ∃ α₁ α₂ α₃ α₄ : ℝ,
        [(α₁ : Real.Angle), (α₂ : Real.Angle), (α₃ : Real.Angle), (α₄ : Real.Angle)].Nodup ∧
        (∀ α ∈ ({α₁, α₂} : Set ℝ),
          Dynamics.IsInflectionPoint (ellipseCausticRay 5 3 O n) α ∧
          ∃ k : ℝ, k ≠ 0 ∧ Dynamics.causticProj (ellipseCausticRay 5 3 O n) α =
            k • Dynamics.confocalTangencyProj 5 3 (Dynamics.confocalEllipseParam 5 3 O)
              (ellipseCausticRay 5 3 O n α)) ∧
        (∀ α ∈ ({α₃, α₄} : Set ℝ),
          Dynamics.IsInflectionPoint (ellipseCausticRay 5 3 O n) α ∧
          ∃ k : ℝ, k ≠ 0 ∧ Dynamics.causticProj (ellipseCausticRay 5 3 O n) α =
            k • Dynamics.confocalTangencyProj 5 3 (Dynamics.confocalHyperbolaParam 5 3 O)
              (ellipseCausticRay 5 3 O n α)) := by
  intro O
  obtain ⟨hO, hnf, hE0, hE9, h9H, hH25⟩ := confocal_ellipse_5_3_point_witness
  obtain ⟨α₁, α₂, α₃, α₄, hnd, _, hE, hH⟩ :=
    theorem_one_ellipse_caustic_cusps (a := 5) (b := 3) (by norm_num) (by norm_num) hO hnf n
  refine ⟨hO, hnf, hE0, hE9, h9H, hH25, α₁, α₂, α₃, α₄, hnd,
    fun α hα ↦ ⟨(hE α hα).2.2.2.1, (hE α hα).2.2.2.2.2.1 (by linarith)⟩,
    fun α hα ↦ ⟨(hH α hα).2.2.2.1, (hH α hα).2.2.2.2.2.1 (by linarith) (by linarith)⟩⟩

/-- Concrete major-axis witnesses on the $(5, 3)$ ellipse: $O_{\mathrm{in}} = (1, 0)$ (between the
foci $\pm 4$, where $\lambda_E = 9$) and $O_{\mathrm{out}} = (9 / 2, 0)$ (between focus and vertex,
where $\lambda_H = 9$) both exhibit the axial inflection points at $\alpha \in \{0, \pi\}$. -/
theorem theorem_one_majorAxis_witness (n : ℕ) :
    let Oin : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let Oout : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![9 / 2, 0]
    Oin ∈ Dynamics.ellipseInterior 5 3 ∧ Dynamics.confocalEllipseParam 5 3 Oin = 9 ∧
      Dynamics.IsInflectionPoint (ellipseCausticRay 5 3 Oin n) 0 ∧
      Dynamics.IsInflectionPoint (ellipseCausticRay 5 3 Oin n) Real.pi ∧
      Oout ∈ Dynamics.ellipseInterior 5 3 ∧ Dynamics.confocalHyperbolaParam 5 3 Oout = 9 ∧
      Dynamics.IsInflectionPoint (ellipseCausticRay 5 3 Oout n) 0 ∧
      Dynamics.IsInflectionPoint (ellipseCausticRay 5 3 Oout n) Real.pi := by
  intro Oin Oout
  have h3 : (0 : ℝ) < 3 := by norm_num
  have h35 : (3 : ℝ) < 5 := by norm_num
  have hOin : Oin ∈ Dynamics.ellipseInterior 5 3 := by
    rw [Dynamics.mem_ellipseInterior_iff]; norm_num [Oin]
  have hOout : Oout ∈ Dynamics.ellipseInterior 5 3 := by
    rw [Dynamics.mem_ellipseInterior_iff]; norm_num [Oout]
  have hEin : Dynamics.confocalEllipseParam 5 3 Oin = 9 := by
    have h := (Dynamics.confocalEllipseParam_eq_sq_b_iff h3 h35.le Oin).mpr
      ⟨by simp [Oin], by norm_num [Oin]⟩
    linarith
  have hHout : Dynamics.confocalHyperbolaParam 5 3 Oout = 9 := by
    have h := (Dynamics.confocalHyperbolaParam_eq_sq_b_iff h3 h35 Oout).mpr
      ⟨by simp [Oout], by norm_num [Oout]⟩
    linarith
  have hmaj := (remark_2a_axial_cusp_coords h3 h35.le n).1
  exact ⟨hOin, hEin, (hmaj 1 hOin).1, (hmaj 1 hOin).2.1,
    hOout, hHout, (hmaj (9 / 2) hOout).1, (hmaj (9 / 2) hOout).2.1⟩

/-- Concrete center witness on the $(5, 3)$ ellipse: for $O = (0, 0)$ ($\lambda_E = 9$,
$\lambda_H = 25$), all four axial rays $0, \pi, \pi / 2, -\pi / 2$ are inflection points of
`ellipseCausticRay 5 3 0 n` for every $n \in \mathbb{N}$. -/
theorem theorem_one_center_witness (n : ℕ) :
    let O : EuclideanSpace ℝ (Fin 2) := 0
    O ∈ Dynamics.ellipseInterior 5 3 ∧ ¬ Dynamics.IsFocusOfEllipse 5 3 O ∧
      Dynamics.confocalEllipseParam 5 3 O = 9 ∧ Dynamics.confocalHyperbolaParam 5 3 O = 25 ∧
      Dynamics.IsInflectionPoint (ellipseCausticRay 5 3 O n) 0 ∧
      Dynamics.IsInflectionPoint (ellipseCausticRay 5 3 O n) Real.pi ∧
      Dynamics.IsInflectionPoint (ellipseCausticRay 5 3 O n) (Real.pi / 2) ∧
      Dynamics.IsInflectionPoint (ellipseCausticRay 5 3 O n) (-(Real.pi / 2)) := by
  intro O
  have h3 : (0 : ℝ) < 3 := by norm_num
  have h35 : (3 : ℝ) < 5 := by norm_num
  have hO : O ∈ Dynamics.ellipseInterior 5 3 := by
    rw [Dynamics.mem_ellipseInterior_iff]; norm_num [O]
  have hnf : ¬ Dynamics.IsFocusOfEllipse 5 3 O := by
    rw [Dynamics.isFocusOfEllipse_iff]; norm_num [O]
  have hE : Dynamics.confocalEllipseParam 5 3 O = 9 := by
    have h := (Dynamics.confocalEllipseParam_eq_sq_b_iff h3 h35.le O).mpr
      ⟨by simp [O], by norm_num [O]⟩
    linarith
  have hH : Dynamics.confocalHyperbolaParam 5 3 O = 25 := by
    have h := (Dynamics.confocalHyperbolaParam_eq_sq_a_iff h3 h35 O).mpr (by simp [O])
    linarith
  have hO0 : O = WithLp.toLp 2 ![0, 0] := by ext i; fin_cases i <;> simp [O]
  obtain ⟨hmaj, hmin⟩ := remark_2a_axial_cusp_coords h3 h35.le n
  have hO' : WithLp.toLp 2 ![(0 : ℝ), 0] ∈ Dynamics.ellipseInterior 5 3 := hO0 ▸ hO
  exact ⟨hO, hnf, hE, hH, hO0.symm ▸ (hmaj 0 hO').1, hO0.symm ▸ (hmaj 0 hO').2.1,
    hO0.symm ▸ (hmin 0 hO').1, hO0.symm ▸ (hmin 0 hO').2.1⟩

/-- Confocal parameter-range separation witness: on the $(5, 3)$ ellipse, the non-focal interior
point $O = (2, 1)$ has confocal ellipse parameter $0 < \lambda_E(O) < 9$ (so
$\neg (9 < \lambda_E(O))$), whereas for $\lambda = 21 \in (9, 25)$ the confocal conic $C_{21}$ is
a hyperbola containing $(4, 6) \notin \mathcal{E}_{5, 3}$ (and every $C_\lambda$ with
$b^2 < \lambda < a^2$ is unbounded, never a confocal ellipse). -/
theorem erratum_case1_lam_range :
    let O : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 6]
    O ∈ Dynamics.ellipseInterior 5 3 ∧ ¬ Dynamics.IsFocusOfEllipse 5 3 O ∧
      0 < Dynamics.confocalEllipseParam 5 3 O ∧ Dynamics.confocalEllipseParam 5 3 O < 3 ^ 2 ∧
      ¬ (3 ^ 2 < Dynamics.confocalEllipseParam 5 3 O) ∧
      (3 ^ 2 < (21 : ℝ) ∧ (21 : ℝ) < 5 ^ 2) ∧
      EuclideanGeometry.IsOnConic (Dynamics.confocalConicMatrix 5 3 21)
        (EuclideanGeometry.affineToProj q) ∧
      q ∉ EuclideanGeometry.axisEllipse 0 5 3 ∧
      (∀ {a b lam : ℝ}, 0 < b → b ^ 2 < lam → lam < a ^ 2 →
        ∀ R : ℝ, ∃ p : EuclideanSpace ℝ (Fin 2),
          EuclideanGeometry.IsOnConic (Dynamics.confocalConicMatrix a b lam)
            (EuclideanGeometry.affineToProj p) ∧ R ≤ ‖p‖) := by
  intro O q
  obtain ⟨hO, hnf, hE0, hE9, _, _⟩ := confocal_ellipse_5_3_point_witness
  refine ⟨hO, hnf, hE0, by linarith, by linarith, ⟨by norm_num, by norm_num⟩, ?_, ?_, ?_⟩
  · rw [Dynamics.isOnConic_confocalConicMatrix_iff_div (by norm_num) (by norm_num)]
    norm_num [q]
  · rw [EuclideanGeometry.mem_axisEllipse_iff]; norm_num [q]
  · intro a b lam _ hb_lt ha_lt R
    set y := max R 0
    have ha_pos : 0 < a ^ 2 - lam := sub_pos.mpr ha_lt
    have hb_neg : 0 < lam - b ^ 2 := sub_pos.mpr hb_lt
    have hrad : 0 ≤ (a ^ 2 - lam) * (1 + y ^ 2 / (lam - b ^ 2)) := by positivity
    let p : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![Real.sqrt ((a ^ 2 - lam) * (1 + y ^ 2 / (lam - b ^ 2))), y]
    refine ⟨p, ?_, ?_⟩
    · rw [Dynamics.isOnConic_confocalConicMatrix_iff_div ha_lt.ne hb_lt.ne']
      simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, Real.sq_sqrt hrad]
      have hne1 : a ^ 2 - lam ≠ 0 := ha_pos.ne'
      have hne2 : b ^ 2 - lam ≠ 0 := (sub_neg.mpr hb_lt).ne
      have hne3 : lam - b ^ 2 ≠ 0 := hb_neg.ne'
      field_simp [hne1, hne2, hne3]; ring
    · have hy_le : y ≤ ‖p‖ := by
        have h1 : |p 1| ≤ ‖p‖ := PiLp.norm_apply_le p 1
        have hp1 : p 1 = y := rfl
        rw [hp1, abs_of_nonneg (le_max_right R 0)] at h1
        exact h1
      exact (le_max_left R 0).trans hy_le

end WitnessesAndErrata

end Papers.arxiv_2406_11074
