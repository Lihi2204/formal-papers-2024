module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shou-Jyun Zou, "Moving frame and spin field
   representations of submanifolds in flat space", arXiv:2406.12855 (v1),
   https://arxiv.org/abs/2406.12855v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12855.SphereExample
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Levi-Civita Metric Curvature Verification for $S^3 \times \mathbb{R}$

This module formalizes the metric curvature consistency check in Subsubsection 3.1.1 (line 537)
of `arXiv:2406.12855v1`, computing the Levi-Civita Christoffel symbols and Riemannian curvature
tensor directly from the induced metric `sphereInducedMetric` and verifying that they match the
moving-frame connection `sphereConnection` and intrinsic curvature `intrinsicCurvature` from
`SphereCurvature`.

## Main declarations

- `sphereInvMetric`, `sphereInvMetric_mul_sphereInducedMetric`: inverse metric $g^{\alpha\beta}$
  of `sphereInducedMetric` and the inverse identity $\sum_\sigma g^{\lambda\sigma} g_{\sigma\mu}
  = \delta^\lambda_\mu$.
- `sphereChristoffel`, `sphereChristoffel_eq`, `sphereChristoffel_symm`: Koszul Levi-Civita
  Christoffel symbols $\Gamma^\lambda_{\alpha\beta}$ of `sphereInducedMetric` and their closed
  form.
- `sphereVielbein_torsionFree_covariant`: torsion-free moving-frame compatibility relating
  `sphereVielbein`, `sphereChristoffel`, and `sphereConnection`.
- `sphereMetricRiemann`, `sphereMetricRiemannLowered`: coordinate Riemann curvature tensor
  $R^\lambda{}_{\sigma\alpha\beta}$ and lowered tensor $R_{\tau\sigma\alpha\beta}$.
- `sphereMetricRiemann_eq`, `sphereMetricRiemann_eq_intrinsicCurvature`,
  `sphereMetricRiemann_vielbein_eq`: closed form and exact consistency with
  `intrinsicCurvature sphereConnection`.
- `sphereMetricRiemann_12`, `sphereMetricRiemann_13`, `sphereMetricRiemann_23`,
  `sphereMetricRiemann_other`: explicit curvature component identities matching
  `eq:curvature_tensors`.

## Source correspondence

- `moving_frame_and_spin_field_representations_of_submainfolds.tex`,
  Subsubsection 3.1.1 ("Example"), lines 536–537, `arXiv:2406.12855v1`.

## Formalization notes

None in the induced metric, Christoffel symbols, or Riemannian curvature consistency check
formalized in this module.
-/

namespace Papers.arxiv_2406_12855

open scoped BigOperators

public section

/-! ### 1. Inverse metric and Levi-Civita Christoffel symbols -/

/-- Inverse metric $g^{\alpha\beta}(x) = \mathrm{diag}(-1, (1+r^2)^2, (1+r^2)^2, (1+r^2)^2)$
of `sphereInducedMetric`. -/
noncomputable def sphereInvMetric (x : Fin 4 → ℝ) (alpha beta : Fin 4) : ℝ :=
  if alpha = beta then (if alpha = 0 then -1 else (1 + spatialRadiusSq x) ^ 2) else 0

theorem sphereInvMetric_def (x : Fin 4 → ℝ) (alpha beta : Fin 4) :
    sphereInvMetric x alpha beta =
      if alpha = beta then (if alpha = 0 then -1 else (1 + spatialRadiusSq x) ^ 2) else 0 := by
  unfold sphereInvMetric; rfl

theorem sphereInvMetric_symm (x : Fin 4 → ℝ) (alpha beta : Fin 4) :
    sphereInvMetric x alpha beta = sphereInvMetric x beta alpha := by
  simp only [sphereInvMetric_def]
  split_ifs with h1 h2 h3 <;> simp_all

/-- Inverse metric identity $\sum_\sigma g^{\lambda\sigma} g_{\sigma\mu} = \delta^\lambda_\mu$. -/
theorem sphereInvMetric_mul_sphereInducedMetric (x : Fin 4 → ℝ) (lam mu : Fin 4) :
    ∑ sigma : Fin 4, sphereInvMetric x lam sigma * sphereInducedMetric x sigma mu =
      if lam = mu then 1 else 0 := by
  have hd_ne : 1 + spatialRadiusSq x ≠ 0 := one_add_spatialRadiusSq_ne_zero x
  rw [Finset.sum_eq_single lam]
  · simp only [sphereInvMetric_def, ↓reduceIte, sphereInducedMetric_eq]
    fin_cases lam <;> fin_cases mu <;> simp [hd_ne]
  · intro sigma _ hne
    simp [sphereInvMetric_def, hne.symm]
  · intro hmem; exact absurd (Finset.mem_univ lam) hmem

/-- Levi-Civita Christoffel symbols $\Gamma^\lambda_{\alpha\beta}(x)$ of `sphereInducedMetric`
defined directly via the Koszul formula. -/
noncomputable def sphereChristoffel (x : Fin 4 → ℝ) (lam alpha beta : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ sigma : Fin 4, sphereInvMetric x lam sigma *
    (fderiv ℝ (fun y ↦ sphereInducedMetric y beta sigma) x (Pi.single alpha 1) +
     fderiv ℝ (fun y ↦ sphereInducedMetric y alpha sigma) x (Pi.single beta 1) -
     fderiv ℝ (fun y ↦ sphereInducedMetric y alpha beta) x (Pi.single sigma 1))

theorem sphereChristoffel_def (x : Fin 4 → ℝ) (lam alpha beta : Fin 4) :
    sphereChristoffel x lam alpha beta =
      (1 / 2 : ℝ) * ∑ sigma : Fin 4, sphereInvMetric x lam sigma *
        (fderiv ℝ (fun y ↦ sphereInducedMetric y beta sigma) x (Pi.single alpha 1) +
         fderiv ℝ (fun y ↦ sphereInducedMetric y alpha sigma) x (Pi.single beta 1) -
         fderiv ℝ (fun y ↦ sphereInducedMetric y alpha beta) x (Pi.single sigma 1)) := by
  unfold sphereChristoffel; rfl

section MetricCalculusHelpers

private lemma fderiv_inv_denom_sq (x : Fin 4 → ℝ) (alpha : Fin 4) :
    fderiv ℝ (fun y : Fin 4 → ℝ ↦ 1 / (1 + spatialRadiusSq y) ^ 2) x (Pi.single alpha 1) =
      (if alpha = 0 then 0 else -4 * x alpha) / (1 + spatialRadiusSq x) ^ 3 := by
  have hd : HasFDerivAt (fun y : Fin 4 → ℝ ↦ 1 / (1 + spatialRadiusSq y))
      (fderiv ℝ (fun y : Fin 4 → ℝ ↦ 1 / (1 + spatialRadiusSq y)) x) x :=
    (hasPartialDerivs_inv_denom.differentiableAt x).hasFDerivAt
  have hfn : (fun y : Fin 4 → ℝ ↦ 1 / (1 + spatialRadiusSq y) ^ 2) =
      fun y ↦ (1 / (1 + spatialRadiusSq y)) * (1 / (1 + spatialRadiusSq y)) := by
    ext y; rw [sq, one_div, one_div, mul_inv]
  have hmul : fderiv ℝ (fun y : Fin 4 → ℝ ↦
      (1 / (1 + spatialRadiusSq y)) * (1 / (1 + spatialRadiusSq y))) x =
      (1 / (1 + spatialRadiusSq x)) • fderiv ℝ (fun y ↦ 1 / (1 + spatialRadiusSq y)) x +
      (1 / (1 + spatialRadiusSq x)) • fderiv ℝ (fun y ↦ 1 / (1 + spatialRadiusSq y)) x :=
    (hd.mul hd).fderiv
  rw [hfn, hmul]
  simp only [add_apply, smul_apply, smul_eq_mul,
    hasPartialDerivs_inv_denom.fderiv_single x alpha]
  have hd_ne : 1 + spatialRadiusSq x ≠ 0 := one_add_spatialRadiusSq_ne_zero x
  by_cases h0 : alpha = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    field_simp [hd_ne]
    ring

private lemma fderiv_sphereInducedMetric (x : Fin 4 → ℝ) (alpha beta gamma : Fin 4) :
    fderiv ℝ (fun y ↦ sphereInducedMetric y beta gamma) x (Pi.single alpha 1) =
      if beta = gamma ∧ beta ≠ 0 then
        (if alpha = 0 then 0 else -4 * x alpha) / (1 + spatialRadiusSq x) ^ 3
      else 0 := by
  by_cases h1 : beta = gamma ∧ beta ≠ 0
  · rcases h1 with ⟨rfl, hb0⟩
    have hfn : (fun y ↦ sphereInducedMetric y beta beta) =
        fun y ↦ 1 / (1 + spatialRadiusSq y) ^ 2 :=
      funext fun y ↦ by simp [sphereInducedMetric_eq, hb0]
    rw [hfn, fderiv_inv_denom_sq]
    simp [hb0]
  · by_cases hbg : beta = gamma
    · subst hbg
      have hb0 : beta = 0 := by tauto
      subst hb0
      have hfn : (fun y ↦ sphereInducedMetric y 0 0) = fun _ ↦ -1 :=
        funext fun y ↦ by simp [sphereInducedMetric_eq]
      rw [hfn, fderiv_const_apply]
      simp
    · have hfn : (fun y ↦ sphereInducedMetric y beta gamma) = fun _ ↦ 0 :=
        funext fun y ↦ by simp [sphereInducedMetric_eq, hbg]
      rw [hfn, fderiv_const_apply]
      simp [hbg]

end MetricCalculusHelpers

/-- Closed-form expression for the Levi-Civita Christoffel symbols $\Gamma^\lambda_{\alpha\beta}$
of `sphereInducedMetric`. -/
theorem sphereChristoffel_eq (x : Fin 4 → ℝ) (lam alpha beta : Fin 4) :
    sphereChristoffel x lam alpha beta =
      if lam = 0 ∨ alpha = 0 ∨ beta = 0 then 0
      else
        ((if alpha = beta then 2 * x lam else 0) -
          (if alpha = lam then 2 * x beta else 0) -
          (if beta = lam then 2 * x alpha else 0)) / (1 + spatialRadiusSq x) := by
  have hd_ne : 1 + spatialRadiusSq x ≠ 0 := one_add_spatialRadiusSq_ne_zero x
  rw [sphereChristoffel_def, Finset.sum_eq_single lam]
  · simp only [sphereInvMetric_def, ↓reduceIte, fderiv_sphereInducedMetric]
    by_cases hl0 : lam = 0
    · subst hl0; simp
    · by_cases ha0 : alpha = 0
      · subst ha0; simp [hl0]
      · by_cases hb0 : beta = 0
        · subst hb0; simp [hl0, ha0]
        · simp only [hl0, ha0, hb0, or_self, ↓reduceIte]
          split_ifs with hbl hal hab <;>
            simp_all <;> field_simp [hd_ne] <;> ring
  · intro sigma _ hne
    simp [sphereInvMetric_def, hne.symm]
  · intro hmem; exact absurd (Finset.mem_univ lam) hmem

theorem sphereChristoffel_symm (x : Fin 4 → ℝ) (lam alpha beta : Fin 4) :
    sphereChristoffel x lam alpha beta = sphereChristoffel x lam beta alpha := by
  rw [sphereChristoffel_eq, sphereChristoffel_eq]
  by_cases h0 : lam = 0 ∨ alpha = 0 ∨ beta = 0
  · have h0' : lam = 0 ∨ beta = 0 ∨ alpha = 0 := by tauto
    simp [h0, h0']
  · have h0' : ¬(lam = 0 ∨ beta = 0 ∨ alpha = 0) := by tauto
    simp only [h0, h0', ↓reduceIte]
    by_cases hab : alpha = beta
    · subst hab; ring
    · have hba : beta ≠ alpha := Ne.symm hab
      simp only [hab, hba, ↓reduceIte]
      ring

/-! ### 2. Compatibility with the Cartan moving frame -/

/-- Torsion-free compatibility between `sphereVielbein`, `sphereChristoffel`, and
`sphereConnection`: $\partial_\alpha \vartheta_\beta{}^\mu -
\sum_\lambda \Gamma^\lambda_{\alpha\beta} \vartheta_\lambda{}^\mu +
\sum_\nu \vartheta_\beta{}^\nu \eta_{\nu\nu} \omega_\alpha{}^{\nu\mu} = 0$. -/
theorem sphereVielbein_torsionFree_covariant (x : Fin 4 → ℝ) (alpha beta mu : Fin 4) :
    fderiv ℝ (fun y ↦ sphereVielbein y beta mu) x (Pi.single alpha 1) -
      ∑ lam : Fin 4, sphereChristoffel x lam alpha beta * sphereVielbein x lam mu +
      ∑ nu : Fin 4,
        sphereVielbein x beta nu * eta (tangentIdx nu) * sphereConnection x alpha nu mu = 0 := by
  have hd_ne : 1 + spatialRadiusSq x ≠ 0 := one_add_spatialRadiusSq_ne_zero x
  have hf : fderiv ℝ (fun y ↦ sphereVielbein y beta mu) x (Pi.single alpha 1) =
      if beta = mu ∧ beta ≠ 0 then
        (if alpha = 0 then 0 else -2 * x alpha) / (1 + spatialRadiusSq x) ^ 2
      else 0 := by
    by_cases h1 : beta = mu ∧ beta ≠ 0
    · rcases h1 with ⟨rfl, hb0⟩
      have hfn : (fun y ↦ sphereVielbein y beta beta) = fun y ↦ 1 / (1 + spatialRadiusSq y) :=
        funext fun y ↦ by simp [sphereVielbein_def, hb0]
      rw [hfn, hasPartialDerivs_inv_denom.fderiv_single x alpha]
      simp [hb0]
    · by_cases hbm : beta = mu
      · subst hbm
        have hb0 : beta = 0 := by tauto
        subst hb0
        have hfn : (fun y ↦ sphereVielbein y 0 0) = fun _ ↦ 1 :=
          funext fun y ↦ by simp [sphereVielbein_def]
        rw [hfn, fderiv_const_apply]
        simp
      · have hfn : (fun y ↦ sphereVielbein y beta mu) = fun _ ↦ 0 :=
          funext fun y ↦ by simp [sphereVielbein_def, hbm]
        rw [hfn, fderiv_const_apply]
        simp [hbm]
  rw [hf, Finset.sum_eq_single mu, Finset.sum_eq_single beta]
  · simp only [sphereChristoffel_eq, sphereVielbein_def, ↓reduceIte, sphereConnection_def]
    by_cases ha0 : alpha = 0
    · subst ha0; simp
    · by_cases hb0 : beta = 0
      · subst hb0; simp [ha0]
      · by_cases hm0 : mu = 0
        · subst hm0; simp [ha0, hb0]
        · have heb : eta (tangentIdx beta) = 1 := by
            fin_cases beta
            · exact absurd rfl hb0
            · exact eta_tangentIdx_succ 0
            · exact eta_tangentIdx_succ 1
            · exact eta_tangentIdx_succ 2
          simp only [ha0, hb0, hm0, or_self, ↓reduceIte, heb, mul_one]
          split_ifs <;> simp_all <;> field_simp [hd_ne] <;> ring
  · intro nu _ hne; simp [sphereVielbein_def, Ne.symm hne]
  · intro hmem; exact absurd (Finset.mem_univ beta) hmem
  · intro lam _ hne; simp [sphereVielbein_def, hne]
  · intro hmem; exact absurd (Finset.mem_univ mu) hmem

/-! ### 3. Coordinate Riemannian curvature tensor and comparison with `intrinsicCurvature` -/

/-- Coordinate Riemannian curvature tensor
$R^\lambda{}_{\sigma\alpha\beta} = \partial_\alpha \Gamma^\lambda_{\beta\sigma} -
\partial_\beta \Gamma^\lambda_{\alpha\sigma} +
\sum_\rho (\Gamma^\lambda_{\alpha\rho}\Gamma^\rho_{\beta\sigma} -
\Gamma^\lambda_{\beta\rho}\Gamma^\rho_{\alpha\sigma})$
computed from `sphereChristoffel`. -/
noncomputable def sphereMetricRiemann (x : Fin 4 → ℝ) (lam sigma alpha beta : Fin 4) : ℝ :=
  fderiv ℝ (fun y ↦ sphereChristoffel y lam beta sigma) x (Pi.single alpha 1) -
    fderiv ℝ (fun y ↦ sphereChristoffel y lam alpha sigma) x (Pi.single beta 1) +
    ∑ rho : Fin 4,
      (sphereChristoffel x lam alpha rho * sphereChristoffel x rho beta sigma -
       sphereChristoffel x lam beta rho * sphereChristoffel x rho alpha sigma)

theorem sphereMetricRiemann_def (x : Fin 4 → ℝ) (lam sigma alpha beta : Fin 4) :
    sphereMetricRiemann x lam sigma alpha beta =
      fderiv ℝ (fun y ↦ sphereChristoffel y lam beta sigma) x (Pi.single alpha 1) -
        fderiv ℝ (fun y ↦ sphereChristoffel y lam alpha sigma) x (Pi.single beta 1) +
        ∑ rho : Fin 4,
          (sphereChristoffel x lam alpha rho * sphereChristoffel x rho beta sigma -
           sphereChristoffel x lam beta rho * sphereChristoffel x rho alpha sigma) := by
  unfold sphereMetricRiemann; rfl

/-- Fully covariant Riemannian curvature tensor $R_{\tau\sigma\alpha\beta} =
\sum_\lambda g_{\tau\lambda} R^\lambda{}_{\sigma\alpha\beta}$. -/
noncomputable def sphereMetricRiemannLowered
    (x : Fin 4 → ℝ) (tau sigma alpha beta : Fin 4) : ℝ :=
  ∑ lam : Fin 4, sphereInducedMetric x tau lam * sphereMetricRiemann x lam sigma alpha beta

theorem sphereMetricRiemannLowered_def (x : Fin 4 → ℝ) (tau sigma alpha beta : Fin 4) :
    sphereMetricRiemannLowered x tau sigma alpha beta =
      ∑ lam : Fin 4,
        sphereInducedMetric x tau lam * sphereMetricRiemann x lam sigma alpha beta := by
  unfold sphereMetricRiemannLowered; rfl

section RiemannHelpers

private noncomputable def coordDenomDerivNum (x : Fin 4 → ℝ) (alpha k : Fin 4) : ℝ :=
  (if alpha = k then 1 + spatialRadiusSq x else 0) -
    x k * (if alpha = 0 then 0 else 2 * x alpha)

private noncomputable def christoffelDerivNum
    (x : Fin 4 → ℝ) (alpha lam u v : Fin 4) : ℝ :=
  if lam = 0 ∨ u = 0 ∨ v = 0 then 0
  else
    (if u = v then 2 else 0) * coordDenomDerivNum x alpha lam -
      (if u = lam then 2 else 0) * coordDenomDerivNum x alpha v -
      (if v = lam then 2 else 0) * coordDenomDerivNum x alpha u

private lemma fderiv_sphereChristoffel_mul_sq (x : Fin 4 → ℝ) (alpha lam u v : Fin 4) :
    fderiv ℝ (fun y ↦ sphereChristoffel y lam u v) x (Pi.single alpha 1) *
      (1 + spatialRadiusSq x) ^ 2 = christoffelDerivNum x alpha lam u v := by
  by_cases h0 : lam = 0 ∨ u = 0 ∨ v = 0
  · have hfn : (fun y ↦ sphereChristoffel y lam u v) = fun _ ↦ 0 :=
      funext fun y ↦ by simp [sphereChristoffel_eq, h0]
    rw [hfn, fderiv_const_apply]; simp [christoffelDerivNum, h0]
  · let c1 : ℝ := if u = v then 2 else 0
    let c2 : ℝ := if u = lam then 2 else 0
    let c3 : ℝ := if v = lam then 2 else 0
    have hfn : (fun y ↦ sphereChristoffel y lam u v) = fun y ↦
        c1 * (y lam / (1 + spatialRadiusSq y)) +
          ((-c2) * (y v / (1 + spatialRadiusSq y)) + (-c3) * (y u / (1 + spatialRadiusSq y))) :=
      funext fun y ↦ by
        simp only [sphereChristoffel_eq, h0, ↓reduceIte, c1, c2, c3]
        split_ifs <;> ring
    have hd := ((hasPartialDerivs_coord_div_denom lam).const_mul c1).add
      (((hasPartialDerivs_coord_div_denom v).const_mul (-c2)).add
        ((hasPartialDerivs_coord_div_denom u).const_mul (-c3)))
    rw [hfn, hd.fderiv_single x alpha]
    simp only [christoffelDerivNum, h0, ↓reduceIte, coordDenomDerivNum, c1, c2, c3, add_mul,
      mul_div_assoc', div_mul_cancel₀ _ (pow_ne_zero 2 (one_add_spatialRadiusSq_ne_zero x))]
    ring

private lemma sphereChristoffel_mul_sq
    (x : Fin 4 → ℝ) (l1 a1 b1 l2 a2 b2 : Fin 4) :
    sphereChristoffel x l1 a1 b1 * sphereChristoffel x l2 a2 b2 *
      (1 + spatialRadiusSq x) ^ 2 =
      (if l1 = 0 ∨ a1 = 0 ∨ b1 = 0 then 0
       else (if a1 = b1 then 2 * x l1 else 0) -
         (if a1 = l1 then 2 * x b1 else 0) - (if b1 = l1 then 2 * x a1 else 0)) *
      (if l2 = 0 ∨ a2 = 0 ∨ b2 = 0 then 0
       else (if a2 = b2 then 2 * x l2 else 0) -
         (if a2 = l2 then 2 * x b2 else 0) - (if b2 = l2 then 2 * x a2 else 0)) := by
  simp only [sphereChristoffel_eq, ite_mul, mul_ite, zero_mul, mul_zero, div_mul_div_comm, ← sq]
  split_ifs <;> simp [div_mul_cancel₀ _ (pow_ne_zero 2 (one_add_spatialRadiusSq_ne_zero x))]

private lemma sphereMetricRiemann_mul_sq (x : Fin 4 → ℝ) (lam sigma alpha beta : Fin 4) :
    sphereMetricRiemann x lam sigma alpha beta * (1 + spatialRadiusSq x) ^ 2 =
      christoffelDerivNum x alpha lam beta sigma -
        christoffelDerivNum x beta lam alpha sigma +
        ∑ rho : Fin 4,
          (sphereChristoffel x lam alpha rho * sphereChristoffel x rho beta sigma *
            (1 + spatialRadiusSq x) ^ 2 -
           sphereChristoffel x lam beta rho * sphereChristoffel x rho alpha sigma *
            (1 + spatialRadiusSq x) ^ 2) := by
  rw [sphereMetricRiemann_def]
  simp only [add_mul, sub_mul, fderiv_sphereChristoffel_mul_sq, Finset.sum_mul]

end RiemannHelpers

/-- Closed-form coordinate Riemann curvature tensor $R^\lambda{}_{\sigma\alpha\beta}$ of
`sphereInducedMetric`. -/
theorem sphereMetricRiemann_eq (x : Fin 4 → ℝ) (lam sigma alpha beta : Fin 4) :
    sphereMetricRiemann x lam sigma alpha beta =
      if alpha ≠ 0 ∧ beta ≠ 0 ∧ alpha ≠ beta then
        if alpha = lam ∧ beta = sigma then 4 / (1 + spatialRadiusSq x) ^ 2
        else if alpha = sigma ∧ beta = lam then -4 / (1 + spatialRadiusSq x) ^ 2
        else 0
      else 0 := by
  have hd_ne : 1 + spatialRadiusSq x ≠ 0 := one_add_spatialRadiusSq_ne_zero x
  rw [← mul_left_inj' (pow_ne_zero 2 hd_ne), sphereMetricRiemann_mul_sq]
  by_cases ha0 : alpha = 0
  · subst ha0
    simp only [christoffelDerivNum, coordDenomDerivNum, sphereChristoffel_mul_sq, Fin.isValue,
      ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_mul, true_or, sub_self, mul_zero,
      Finset.sum_const_zero, add_zero, or_true]
    split_ifs <;> simp_all
  by_cases hb0 : beta = 0
  · subst hb0
    simp only [christoffelDerivNum, coordDenomDerivNum, sphereChristoffel_mul_sq, Fin.isValue,
      ne_eq, not_true_eq_false, false_and, and_false, ↓reduceIte, zero_mul, true_or, sub_self,
      mul_zero, Finset.sum_const_zero, add_zero, or_true]
    split_ifs <;> simp_all
  by_cases hab : alpha = beta
  · subst hab; simp
  by_cases hls : lam = 0 ∨ sigma = 0
  · rcases hls with rfl | rfl <;>
      simp [ha0, hb0, christoffelDerivNum, sphereChristoffel_mul_sq]
  push Not at hls
  rcases hls with ⟨hl0, hs0⟩
  simp only [Fin.sum_univ_four, sphereChristoffel_mul_sq]
  fin_cases alpha <;> try exact absurd rfl ha0
  all_goals fin_cases beta <;> try exact absurd rfl hb0
  all_goals try exact absurd rfl hab
  all_goals fin_cases lam <;> try exact absurd rfl hl0
  all_goals fin_cases sigma <;> try exact absurd rfl hs0
  all_goals simp [christoffelDerivNum, coordDenomDerivNum, spatialRadiusSq_def]
  all_goals field_simp [hd_ne]
  all_goals ring

/-- Exact consistency of the coordinate Riemann tensor `sphereMetricRiemann` with the
moving-frame intrinsic curvature `intrinsicCurvature sphereConnection` (line 537 of
`arXiv:2406.12855v1`), accounting for the index transpose between $\nabla\partial_\sigma$ and
$\nabla \mathbf{e}_\mu$. -/
theorem sphereMetricRiemann_eq_intrinsicCurvature
    (x : Fin 4 → ℝ) (mu nu alpha beta : Fin 4) :
    sphereMetricRiemann x mu nu alpha beta =
      intrinsicCurvature sphereConnection x alpha beta nu mu := by
  rw [sphereMetricRiemann_eq, sphere_intrinsicCurvature_eq]
  split_ifs with h0 h1 h2 h3 <;> simp_all

theorem sphereMetricRiemann_eq_neg_intrinsicCurvature
    (x : Fin 4 → ℝ) (mu nu alpha beta : Fin 4) :
    sphereMetricRiemann x mu nu alpha beta =
      -intrinsicCurvature sphereConnection x alpha beta mu nu := by
  rw [sphereMetricRiemann_eq, sphere_intrinsicCurvature_eq]
  split_ifs with h0 h1 h2 <;> simp_all <;> ring

/-- Vielbein intertwining identity connecting `sphereMetricRiemann` and
`intrinsicCurvature sphereConnection`. -/
theorem sphereMetricRiemann_vielbein_eq
    (x : Fin 4 → ℝ) (sigma nu alpha beta : Fin 4) :
    ∑ lam : Fin 4, sphereMetricRiemann x lam sigma alpha beta * sphereVielbein x lam nu =
      ∑ mu : Fin 4,
        sphereVielbein x sigma mu * eta (tangentIdx mu) *
          intrinsicCurvature sphereConnection x alpha beta mu nu := by
  rw [Finset.sum_eq_single nu, Finset.sum_eq_single sigma]
  · rw [sphereMetricRiemann_eq_intrinsicCurvature]
    by_cases hs0 : sigma = 0
    · subst hs0
      simp only [sphere_intrinsicCurvature_eq, ne_eq]
      split_ifs <;> simp_all
    · by_cases hn0 : nu = 0
      · subst hn0
        simp only [sphere_intrinsicCurvature_eq, ne_eq]
        split_ifs <;> simp_all
      · have hes : eta (tangentIdx sigma) = 1 := by
          fin_cases sigma
          · exact absurd rfl hs0
          · exact eta_tangentIdx_succ 0
          · exact eta_tangentIdx_succ 1
          · exact eta_tangentIdx_succ 2
        simp [sphereVielbein_def, hs0, hn0, hes, mul_comm]
  · intro mu _ hne; simp [sphereVielbein_def, hne.symm]
  · intro hmem; exact absurd (Finset.mem_univ sigma) hmem
  · intro lam _ hne; simp [sphereVielbein_def, hne]
  · intro hmem; exact absurd (Finset.mem_univ nu) hmem

/-! ### 4. Explicit component checks matching `eq:curvature_tensors` -/

theorem sphereMetricRiemann_12 (x : Fin 4 → ℝ) :
    sphereMetricRiemann x 1 2 1 2 = 4 / (1 + spatialRadiusSq x) ^ 2 ∧
      sphereMetricRiemann x 1 2 2 1 = -4 / (1 + spatialRadiusSq x) ^ 2 := by
  refine ⟨?_, ?_⟩ <;> simp [sphereMetricRiemann_eq]

theorem sphereMetricRiemann_13 (x : Fin 4 → ℝ) :
    sphereMetricRiemann x 1 3 1 3 = 4 / (1 + spatialRadiusSq x) ^ 2 ∧
      sphereMetricRiemann x 1 3 3 1 = -4 / (1 + spatialRadiusSq x) ^ 2 := by
  refine ⟨?_, ?_⟩ <;> simp [sphereMetricRiemann_eq]

theorem sphereMetricRiemann_23 (x : Fin 4 → ℝ) :
    sphereMetricRiemann x 2 3 2 3 = 4 / (1 + spatialRadiusSq x) ^ 2 ∧
      sphereMetricRiemann x 2 3 3 2 = -4 / (1 + spatialRadiusSq x) ^ 2 := by
  refine ⟨?_, ?_⟩ <;> simp [sphereMetricRiemann_eq]

theorem sphereMetricRiemann_other (x : Fin 4 → ℝ) {lam sigma alpha beta : Fin 4}
    (h1 : ¬(alpha = lam ∧ beta = sigma)) (h2 : ¬(alpha = sigma ∧ beta = lam)) :
    sphereMetricRiemann x lam sigma alpha beta = 0 := by
  rw [sphereMetricRiemann_eq]
  split_ifs <;> simp_all

theorem sphereMetricRiemannLowered_eq (x : Fin 4 → ℝ) (tau sigma alpha beta : Fin 4) :
    sphereMetricRiemannLowered x tau sigma alpha beta =
      if alpha ≠ 0 ∧ beta ≠ 0 ∧ alpha ≠ beta then
        if alpha = tau ∧ beta = sigma then 4 / (1 + spatialRadiusSq x) ^ 4
        else if alpha = sigma ∧ beta = tau then -4 / (1 + spatialRadiusSq x) ^ 4
        else 0
      else 0 := by
  rw [sphereMetricRiemannLowered_def, Finset.sum_eq_single tau]
  · simp only [sphereInducedMetric_eq, ↓reduceIte, sphereMetricRiemann_eq]
    by_cases ht0 : tau = 0
    · subst ht0
      split_ifs <;> simp_all
    · simp only [ht0, ↓reduceIte]
      split_ifs <;> simp_all <;> field_simp [one_add_spatialRadiusSq_ne_zero x]
  · intro lam _ hne; simp [sphereInducedMetric_eq, hne.symm]
  · intro hmem; exact absurd (Finset.mem_univ tau) hmem

theorem sphereMetricRiemannLowered_12 (x : Fin 4 → ℝ) :
    sphereMetricRiemannLowered x 1 2 1 2 = 4 / (1 + spatialRadiusSq x) ^ 4 := by
  simp [sphereMetricRiemannLowered_eq]

theorem sphereMetricRiemannLowered_13 (x : Fin 4 → ℝ) :
    sphereMetricRiemannLowered x 1 3 1 3 = 4 / (1 + spatialRadiusSq x) ^ 4 := by
  simp [sphereMetricRiemannLowered_eq]

theorem sphereMetricRiemannLowered_23 (x : Fin 4 → ℝ) :
    sphereMetricRiemannLowered x 2 3 2 3 = 4 / (1 + spatialRadiusSq x) ^ 4 := by
  simp [sphereMetricRiemannLowered_eq]

theorem sphereMetricRiemannLowered_other (x : Fin 4 → ℝ) {tau sigma alpha beta : Fin 4}
    (h1 : ¬(alpha = tau ∧ beta = sigma)) (h2 : ¬(alpha = sigma ∧ beta = tau)) :
    sphereMetricRiemannLowered x tau sigma alpha beta = 0 := by
  rw [sphereMetricRiemannLowered_eq]
  split_ifs <;> simp_all

end

end Papers.arxiv_2406_12855
