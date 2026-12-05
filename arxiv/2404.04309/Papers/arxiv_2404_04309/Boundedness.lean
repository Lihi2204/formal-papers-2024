module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasile Berinde, "An inertial self-adaptive
   algorithm for solving split feasibility problems and fixed point problems in the class of
   demicontractive mappings", arXiv:2404.04309v1, https://arxiv.org/abs/2404.04309. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_04309.Preliminaries

/-!
# Step Descent Bounds and Sequence Boundedness (Section 3, Lemma 6)

This module proves the per-step squared-norm and norm estimates for Algorithm 1 together with
Lemma 6 (`\label{lem6}`) of `arXiv:2404.04309v1`:

- **Step inequalities**: `\eqref{3.5}` (`norm_hybridInertialStepY_sub_sq_le`), `\eqref{3.6}`
  (`norm_hybridInertialStepY_sub_le`), `\eqref{eq-14}` (`norm_hybridInertialAuxV_sub_sq_le`),
  `\eqref{3.8}` (`norm_hybridInertialAuxV_sub_le`), and `\eqref{3.21}`
  (`norm_inertialExtrapolate_sub_sq_le`).
- **Boundedness lemma (`\label{lem6}`, `\eqref{3.10}`)**:
  `bounded_norm_sub_of_hybridInertialSeq` and `bounded_sequences_of_hybridInertialSeq`, showing
  that $\{\|x_n - x^*\|\}$, $\{\|u_n - x^*\|\}$, $\{\|v_n - x^*\|\}$, and
  $\{\|g(x_n) - x^*\|\}$ are uniformly bounded whenever
  $x^* \in \mathrm{Fix}(S) \cap \mathrm{SFP}(C, Q)$.

## Main declarations

- `norm_hybridInertialStepY_sub_sq_le`, `norm_hybridInertialStepY_sub_le`
- `norm_hybridInertialAuxV_sub_sq_le`, `norm_hybridInertialAuxV_sub_le`
- `norm_inertialExtrapolate_sub_sq_le`
- `bounded_norm_sub_of_hybridInertialSeq`, `bounded_sequences_of_hybridInertialSeq`

## Source correspondence

Anchored to `main.tex` (`arXiv:2404.04309v1`):
- `\eqref{3.3}`–`\eqref{3.10}`, `\label{lem6}`: `norm_hybridInertialStepY_sub_sq_le`,
  `norm_hybridInertialStepY_sub_le`, `norm_hybridInertialAuxV_sub_sq_le`,
  `norm_hybridInertialAuxV_sub_le`, `bounded_norm_sub_of_hybridInertialSeq`
- `\eqref{3.21}`: `norm_inertialExtrapolate_sub_sq_le`
-/

public section

namespace Papers.arxiv_2404_04309

open Filter Set
open scoped Topology

section StepBounds

variable {H₁ H₂ : Type*}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

private lemma neg_four_mul_stepsize_add_sq_norm_sq_eq (Q : Set H₂) (hneQ : Q.Nonempty)
    (hclQ : IsClosed Q) (hconvQ : Convex ℝ Q) (A : H₁ →L[ℝ] H₂) (ρ : ℕ → ℝ) (u : ℕ → H₁)
    (n : ℕ) :
    -4 * adaptiveStepsize Q hneQ hclQ hconvQ A ρ u n * sfpObjective Q hneQ hclQ hconvQ A (u n) +
        adaptiveStepsize Q hneQ hclQ hconvQ A ρ u n ^ 2 *
          ‖sfpGrad Q hneQ hclQ hconvQ A (u n)‖ ^ 2 =
      -(ρ n * (4 - ρ n) *
        (sfpObjective Q hneQ hclQ hconvQ A (u n) ^ 2 /
          ‖sfpGrad Q hneQ hclQ hconvQ A (u n)‖ ^ 2)) := by
  by_cases hgrad : sfpGrad Q hneQ hclQ hconvQ A (u n) = 0
  · simp [hgrad]
  · have hnorm : ‖sfpGrad Q hneQ hclQ hconvQ A (u n)‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (norm_ne_zero_iff.mpr hgrad)
    rw [adaptiveStepsize_def]
    field_simp
    ring

/-- **Key squared-norm descent bound \eqref{3.5}** for the intermediate iterate $y_n$:
$$\|y_n - x^*\|^2 \le \|u_n - x^*\|^2 - (1 - \delta_n)\rho_n(4 - \rho_n)
  \frac{f^2(u_n)}{\|\nabla f(u_n)\|^2} - \delta_n(1 - \delta_n)
  \|S_\lambda u_n - u_n + \tau_n \nabla f(u_n)\|^2 - \|z_n - y_n\|^2.$$ -/
theorem norm_hybridInertialStepY_sub_sq_le {C : Set H₁} (hneC : C.Nonempty) (hclC : IsClosed C)
    (hconvC : Convex ℝ C) {Q : Set H₂} (hneQ : Q.Nonempty) (hclQ : IsClosed Q)
    (hconvQ : Convex ℝ Q) (A : H₁ →L[ℝ] H₂) {k : ℝ} {S : H₁ → H₁}
    (hS : IsDemicontractiveMap Set.univ k S) {lam : ℝ} (hlam : lam ∈ Set.Ioo 0 (1 - k))
    {ρ δ : ℕ → ℝ} (hρ₀ : ∀ n, 0 ≤ ρ n) (hδ₀ : ∀ n, 0 ≤ δ n) (hδ₁ : ∀ n, δ n ≤ 1)
    (u : ℕ → H₁) {xStar : H₁} (hxStar : xStar ∈ fixedPointsOn Set.univ S ∩ sfpSet C Q A)
    (n : ℕ) :
    let T := krasnoselskiiAvg lam S
    let f := sfpObjective Q hneQ hclQ hconvQ A
    let gradF := sfpGrad Q hneQ hclQ hconvQ A
    let τ := adaptiveStepsize Q hneQ hclQ hconvQ A ρ u
    let z := (1 - δ n) • (u n - τ n • gradF (u n)) + δ n • T (u n)
    let y := hybridInertialStepY C hneC hclC hconvC Q hneQ hclQ hconvQ A S lam ρ δ u
    ‖y n - xStar‖ ^ 2 ≤
      ‖u n - xStar‖ ^ 2 -
        (1 - δ n) * ρ n * (4 - ρ n) * (f (u n) ^ 2 / ‖gradF (u n)‖ ^ 2) -
        δ n * (1 - δ n) * ‖T (u n) - u n + τ n • gradF (u n)‖ ^ 2 -
        ‖z - y n‖ ^ 2 := by
  dsimp only
  set T := krasnoselskiiAvg lam S
  set f := sfpObjective Q hneQ hclQ hconvQ A
  set gradF := sfpGrad Q hneQ hclQ hconvQ A
  set τ := adaptiveStepsize Q hneQ hclQ hconvQ A ρ u
  set z := (1 - δ n) • (u n - τ n • gradF (u n)) + δ n • T (u n)
  set y := hybridInertialStepY C hneC hclC hconvC Q hneQ hclQ hconvQ A S lam ρ δ u
  obtain ⟨hxFix, hxSFP⟩ := hxStar
  obtain ⟨hxC, hxQ⟩ := (mem_sfpSet_iff).mp hxSFP
  have hproj : ‖y n - xStar‖ ^ 2 ≤ ‖z - xStar‖ ^ 2 - ‖z - y n‖ ^ 2 := by
    simpa only [y, hybridInertialStepY_apply, z, T, gradF, τ] using
      norm_hilbertProjection_sub_sq_le_sub_fixed_sq hneC hclC hconvC z hxC
  have hz_split :
      z - xStar =
        δ n • (T (u n) - xStar) + (1 - δ n) • (u n - τ n • gradF (u n) - xStar) := by
    dsimp only [z]
    module
  have hdiff_eq :
      (T (u n) - xStar) - (u n - τ n • gradF (u n) - xStar) =
        T (u n) - u n + τ n • gradF (u n) := by
    abel
  have hz_combo :
      ‖z - xStar‖ ^ 2 =
        δ n * ‖T (u n) - xStar‖ ^ 2 + (1 - δ n) * ‖u n - τ n • gradF (u n) - xStar‖ ^ 2 -
          δ n * (1 - δ n) * ‖T (u n) - u n + τ n • gradF (u n)‖ ^ 2 := by
    rw [hz_split, norm_combo_sq_mem_Icc, hdiff_eq]
  have hqne : IsQuasiNonexpansiveMap Set.univ T :=
    hS.isQuasiNonexpansiveMap_krasnoselskiiAvg hlam
  have hxFixT : xStar ∈ fixedPointsOn Set.univ T := by
    rwa [fixedPointsOn_krasnoselskiiAvg hlam.1.ne' Set.univ S]
  have hT_bound : ‖T (u n) - xStar‖ ^ 2 ≤ ‖u n - xStar‖ ^ 2 := by
    have h1 := hqne.2 (Set.mem_univ (u n)) hxFixT
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hgrad_exp :
      ‖u n - τ n • gradF (u n) - xStar‖ ^ 2 ≤
        ‖u n - xStar‖ ^ 2 -
          ρ n * (4 - ρ n) * (f (u n) ^ 2 / ‖gradF (u n)‖ ^ 2) := by
    have hexp :
        ‖u n - τ n • gradF (u n) - xStar‖ ^ 2 =
          ‖u n - xStar‖ ^ 2 - 2 * τ n * inner ℝ (gradF (u n)) (u n - xStar) +
            τ n ^ 2 * ‖gradF (u n)‖ ^ 2 := by
      have hsub : u n - τ n • gradF (u n) - xStar = (u n - xStar) - τ n • gradF (u n) := by abel
      rw [hsub, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        inner_smul_right, real_inner_comm (u n - xStar)]
      ring
    have hτ0 : 0 ≤ τ n := adaptiveStepsize_nonneg Q hneQ hclQ hconvQ A hρ₀ u n
    have hdesc : 2 * f (u n) ≤ inner ℝ (gradF (u n)) (u n - xStar) :=
      inner_sfpGrad_sub_ge_two_mul_sfpObjective hneQ hclQ hconvQ A hxQ (u n)
    have hquad := neg_four_mul_stepsize_add_sq_norm_sq_eq Q hneQ hclQ hconvQ A ρ u n
    nlinarith
  have hδn0 : 0 ≤ δ n := hδ₀ n
  have h1δ : 0 ≤ 1 - δ n := sub_nonneg.mpr (hδ₁ n)
  have h1δ_id :
      δ n * ‖u n - xStar‖ ^ 2 +
          (1 - δ n) * (‖u n - xStar‖ ^ 2 - ρ n * (4 - ρ n) * (f (u n) ^ 2 / ‖gradF (u n)‖ ^ 2)) =
        ‖u n - xStar‖ ^ 2 - (1 - δ n) * ρ n * (4 - ρ n) * (f (u n) ^ 2 / ‖gradF (u n)‖ ^ 2) := by
    ring
  nlinarith

/-- **Norm contraction bound \eqref{3.6}**: $\|y_n - x^*\| \le \|u_n - x^*\|$. -/
theorem norm_hybridInertialStepY_sub_le {C : Set H₁} (hneC : C.Nonempty) (hclC : IsClosed C)
    (hconvC : Convex ℝ C) {Q : Set H₂} (hneQ : Q.Nonempty) (hclQ : IsClosed Q)
    (hconvQ : Convex ℝ Q) (A : H₁ →L[ℝ] H₂) {k : ℝ} {S : H₁ → H₁}
    (hS : IsDemicontractiveMap Set.univ k S) {lam : ℝ} (hlam : lam ∈ Set.Ioo 0 (1 - k))
    {ρ δ : ℕ → ℝ} (hρ₀ : ∀ n, 0 ≤ ρ n) (hρ₄ : ∀ n, ρ n ≤ 4) (hδ₀ : ∀ n, 0 ≤ δ n)
    (hδ₁ : ∀ n, δ n ≤ 1) (u : ℕ → H₁) {xStar : H₁}
    (hxStar : xStar ∈ fixedPointsOn Set.univ S ∩ sfpSet C Q A) (n : ℕ) :
    ‖hybridInertialStepY C hneC hclC hconvC Q hneQ hclQ hconvQ A S lam ρ δ u n - xStar‖ ≤
      ‖u n - xStar‖ := by
  have hsq := norm_hybridInertialStepY_sub_sq_le hneC hclC hconvC hneQ hclQ hconvQ A hS hlam
    hρ₀ hδ₀ hδ₁ u hxStar n
  dsimp only at hsq
  have h1 : 0 ≤ (1 - δ n) * ρ n * (4 - ρ n) *
      (sfpObjective Q hneQ hclQ hconvQ A (u n) ^ 2 /
        ‖sfpGrad Q hneQ hclQ hconvQ A (u n)‖ ^ 2) := by
    have h4ρ : 0 ≤ 4 - ρ n := sub_nonneg.mpr (hρ₄ n)
    have h1δ : 0 ≤ 1 - δ n := sub_nonneg.mpr (hδ₁ n)
    positivity [hρ₀ n]
  have h2 : 0 ≤ δ n * (1 - δ n) *
      ‖krasnoselskiiAvg lam S (u n) - u n +
        adaptiveStepsize Q hneQ hclQ hconvQ A ρ u n •
          sfpGrad Q hneQ hclQ hconvQ A (u n)‖ ^ 2 := by
    have h1δ : 0 ≤ 1 - δ n := sub_nonneg.mpr (hδ₁ n)
    positivity [hδ₀ n]
  have h3 : 0 ≤ ‖(1 - δ n) • (u n - adaptiveStepsize Q hneQ hclQ hconvQ A ρ u n •
        sfpGrad Q hneQ hclQ hconvQ A (u n)) +
      δ n • krasnoselskiiAvg lam S (u n) -
      hybridInertialStepY C hneC hclC hconvC Q hneQ hclQ hconvQ A S lam ρ δ u n‖ ^ 2 :=
    sq_nonneg _
  have hsq' :
      ‖hybridInertialStepY C hneC hclC hconvC Q hneQ hclQ hconvQ A S lam ρ δ u n - xStar‖ ^ 2 ≤
        ‖u n - xStar‖ ^ 2 := by
    linarith
  nlinarith [norm_nonneg
    (hybridInertialStepY C hneC hclC hconvC Q hneQ hclQ hconvQ A S lam ρ δ u n - xStar),
    norm_nonneg (u n - xStar)]

/-- **Auxiliary squared-norm descent bound \eqref{eq-14}** for
$v_n = \frac{1}{1 - \alpha_n}(\beta_n u_n + \gamma_n y_n)$. -/
theorem norm_hybridInertialAuxV_sub_sq_le {C : Set H₁} (hneC : C.Nonempty) (hclC : IsClosed C)
    (hconvC : Convex ℝ C) {Q : Set H₂} (hneQ : Q.Nonempty) (hclQ : IsClosed Q)
    (hconvQ : Convex ℝ Q) (A : H₁ →L[ℝ] H₂) {k : ℝ} {S : H₁ → H₁}
    (hS : IsDemicontractiveMap Set.univ k S) {lam : ℝ} (hlam : lam ∈ Set.Ioo 0 (1 - k))
    {ρ α β γ δ : ℕ → ℝ} (hρ₀ : ∀ n, 0 ≤ ρ n) (hα₁ : ∀ n, α n < 1)
    (hβ₀ : ∀ n, 0 ≤ β n) (hγ₀ : ∀ n, 0 ≤ γ n) (hsum : ∀ n, α n + β n + γ n = 1)
    (hδ₀ : ∀ n, 0 ≤ δ n) (hδ₁ : ∀ n, δ n ≤ 1) (u : ℕ → H₁) {xStar : H₁}
    (hxStar : xStar ∈ fixedPointsOn Set.univ S ∩ sfpSet C Q A) (n : ℕ) :
    let T := krasnoselskiiAvg lam S
    let f := sfpObjective Q hneQ hclQ hconvQ A
    let gradF := sfpGrad Q hneQ hclQ hconvQ A
    let τ := adaptiveStepsize Q hneQ hclQ hconvQ A ρ u
    let z := (1 - δ n) • (u n - τ n • gradF (u n)) + δ n • T (u n)
    let y := hybridInertialStepY C hneC hclC hconvC Q hneQ hclQ hconvQ A S lam ρ δ u
    let v := hybridInertialAuxV α β γ u y
    ‖v n - xStar‖ ^ 2 ≤
      ‖u n - xStar‖ ^ 2 -
        (1 - δ n) * (γ n / (1 - α n)) * ρ n * (4 - ρ n) * (f (u n) ^ 2 / ‖gradF (u n)‖ ^ 2) -
        δ n * (1 - δ n) * (γ n / (1 - α n)) * ‖T (u n) - u n + τ n • gradF (u n)‖ ^ 2 -
        (γ n / (1 - α n)) * ‖z - y n‖ ^ 2 := by
  dsimp only
  set T := krasnoselskiiAvg lam S
  set f := sfpObjective Q hneQ hclQ hconvQ A
  set gradF := sfpGrad Q hneQ hclQ hconvQ A
  set τ := adaptiveStepsize Q hneQ hclQ hconvQ A ρ u
  set z := (1 - δ n) • (u n - τ n • gradF (u n)) + δ n • T (u n)
  set y := hybridInertialStepY C hneC hclC hconvC Q hneQ hclQ hconvQ A S lam ρ δ u
  set v := hybridInertialAuxV α β γ u y
  have h1α : 0 < 1 - α n := sub_pos.mpr (hα₁ n)
  have hcoeff_sum : β n / (1 - α n) + γ n / (1 - α n) = 1 := by
    rw [← add_div, div_eq_one_iff_eq h1α.ne']
    linarith [hsum n]
  have h1_sub_coeff : 1 - β n / (1 - α n) = γ n / (1 - α n) := by linarith
  have hv_split :
      v n - xStar =
        (β n / (1 - α n)) • (u n - xStar) + (1 - β n / (1 - α n)) • (y n - xStar) := by
    dsimp only [v]
    rw [h1_sub_coeff, hybridInertialAuxV_apply, smul_add, smul_smul, smul_smul,
      ← div_eq_inv_mul, ← div_eq_inv_mul, smul_sub, smul_sub]
    have hcx : (β n / (1 - α n)) • xStar + (γ n / (1 - α n)) • xStar = xStar := by
      rw [← add_smul, hcoeff_sum, one_smul]
    calc (β n / (1 - α n)) • u n + (γ n / (1 - α n)) • y n - xStar
        = (β n / (1 - α n)) • u n + (γ n / (1 - α n)) • y n -
            ((β n / (1 - α n)) • xStar + (γ n / (1 - α n)) • xStar) := by rw [hcx]
      _ = (β n / (1 - α n)) • u n - (β n / (1 - α n)) • xStar +
            ((γ n / (1 - α n)) • y n - (γ n / (1 - α n)) • xStar) := by abel
  have hv_combo :
      ‖v n - xStar‖ ^ 2 ≤
        (β n / (1 - α n)) * ‖u n - xStar‖ ^ 2 + (γ n / (1 - α n)) * ‖y n - xStar‖ ^ 2 := by
    rw [hv_split, norm_combo_sq_mem_Icc, h1_sub_coeff]
    have hnonneg :
        0 ≤ (β n / (1 - α n)) * (γ n / (1 - α n)) * ‖(u n - xStar) - (y n - xStar)‖ ^ 2 := by
      have hb : 0 ≤ β n / (1 - α n) := div_nonneg (hβ₀ n) h1α.le
      have hg : 0 ≤ γ n / (1 - α n) := div_nonneg (hγ₀ n) h1α.le
      positivity
    linarith
  have hy_sq := norm_hybridInertialStepY_sub_sq_le hneC hclC hconvC hneQ hclQ hconvQ A hS hlam
    hρ₀ hδ₀ hδ₁ u hxStar n
  dsimp only at hy_sq
  have hg : 0 ≤ γ n / (1 - α n) := div_nonneg (hγ₀ n) h1α.le
  have hmul :
      (γ n / (1 - α n)) * ‖y n - xStar‖ ^ 2 ≤
        (γ n / (1 - α n)) *
          (‖u n - xStar‖ ^ 2 -
            (1 - δ n) * ρ n * (4 - ρ n) * (f (u n) ^ 2 / ‖gradF (u n)‖ ^ 2) -
            δ n * (1 - δ n) * ‖T (u n) - u n + τ n • gradF (u n)‖ ^ 2 -
            ‖z - y n‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hy_sq hg
  have hid :
      (β n / (1 - α n)) * ‖u n - xStar‖ ^ 2 + (γ n / (1 - α n)) * ‖u n - xStar‖ ^ 2 =
        ‖u n - xStar‖ ^ 2 := by
    rw [← add_mul, hcoeff_sum, one_mul]
  linarith [show (γ n / (1 - α n)) *
      (‖u n - xStar‖ ^ 2 -
        (1 - δ n) * ρ n * (4 - ρ n) * (f (u n) ^ 2 / ‖gradF (u n)‖ ^ 2) -
        δ n * (1 - δ n) * ‖T (u n) - u n + τ n • gradF (u n)‖ ^ 2 -
        ‖z - y n‖ ^ 2) =
      (γ n / (1 - α n)) * ‖u n - xStar‖ ^ 2 -
        (1 - δ n) * (γ n / (1 - α n)) * ρ n * (4 - ρ n) * (f (u n) ^ 2 / ‖gradF (u n)‖ ^ 2) -
        δ n * (1 - δ n) * (γ n / (1 - α n)) * ‖T (u n) - u n + τ n • gradF (u n)‖ ^ 2 -
        (γ n / (1 - α n)) * ‖z - y n‖ ^ 2 by ring]

/-- **Auxiliary norm bound \eqref{3.8}**: $\|v_n - x^*\| \le \|u_n - x^*\|$. -/
theorem norm_hybridInertialAuxV_sub_le {C : Set H₁} (hneC : C.Nonempty) (hclC : IsClosed C)
    (hconvC : Convex ℝ C) {Q : Set H₂} (hneQ : Q.Nonempty) (hclQ : IsClosed Q)
    (hconvQ : Convex ℝ Q) (A : H₁ →L[ℝ] H₂) {k : ℝ} {S : H₁ → H₁}
    (hS : IsDemicontractiveMap Set.univ k S) {lam : ℝ} (hlam : lam ∈ Set.Ioo 0 (1 - k))
    {ρ α β γ δ : ℕ → ℝ} (hρ₀ : ∀ n, 0 ≤ ρ n) (hρ₄ : ∀ n, ρ n ≤ 4) (hα₁ : ∀ n, α n < 1)
    (hβ₀ : ∀ n, 0 ≤ β n) (hγ₀ : ∀ n, 0 ≤ γ n) (hsum : ∀ n, α n + β n + γ n = 1)
    (hδ₀ : ∀ n, 0 ≤ δ n) (hδ₁ : ∀ n, δ n ≤ 1) (u : ℕ → H₁) {xStar : H₁}
    (hxStar : xStar ∈ fixedPointsOn Set.univ S ∩ sfpSet C Q A) (n : ℕ) :
    let y := hybridInertialStepY C hneC hclC hconvC Q hneQ hclQ hconvQ A S lam ρ δ u
    ‖hybridInertialAuxV α β γ u y n - xStar‖ ≤ ‖u n - xStar‖ := by
  dsimp only
  have hsq := norm_hybridInertialAuxV_sub_sq_le hneC hclC hconvC hneQ hclQ hconvQ A hS hlam
    hρ₀ hα₁ hβ₀ hγ₀ hsum hδ₀ hδ₁ u hxStar n
  dsimp only at hsq
  have h1α : 0 < 1 - α n := sub_pos.mpr (hα₁ n)
  have hg : 0 ≤ γ n / (1 - α n) := div_nonneg (hγ₀ n) h1α.le
  have h1 : 0 ≤ (1 - δ n) * (γ n / (1 - α n)) * ρ n * (4 - ρ n) *
      (sfpObjective Q hneQ hclQ hconvQ A (u n) ^ 2 /
        ‖sfpGrad Q hneQ hclQ hconvQ A (u n)‖ ^ 2) := by
    have h4ρ : 0 ≤ 4 - ρ n := sub_nonneg.mpr (hρ₄ n)
    have h1δ : 0 ≤ 1 - δ n := sub_nonneg.mpr (hδ₁ n)
    positivity [hρ₀ n]
  have h2 : 0 ≤ δ n * (1 - δ n) * (γ n / (1 - α n)) *
      ‖krasnoselskiiAvg lam S (u n) - u n +
        adaptiveStepsize Q hneQ hclQ hconvQ A ρ u n •
          sfpGrad Q hneQ hclQ hconvQ A (u n)‖ ^ 2 := by
    have h1δ : 0 ≤ 1 - δ n := sub_nonneg.mpr (hδ₁ n)
    positivity [hδ₀ n]
  have h3 : 0 ≤ (γ n / (1 - α n)) *
      ‖(1 - δ n) • (u n - adaptiveStepsize Q hneQ hclQ hconvQ A ρ u n •
          sfpGrad Q hneQ hclQ hconvQ A (u n)) +
        δ n • krasnoselskiiAvg lam S (u n) -
        hybridInertialStepY C hneC hclC hconvC Q hneQ hclQ hconvQ A S lam ρ δ u n‖ ^ 2 :=
    mul_nonneg hg (sq_nonneg _)
  have hsq' :
      ‖hybridInertialAuxV α β γ u
        (hybridInertialStepY C hneC hclC hconvC Q hneQ hclQ hconvQ A S lam ρ δ u) n - xStar‖ ^ 2 ≤
        ‖u n - xStar‖ ^ 2 := by
    linarith
  nlinarith [norm_nonneg (hybridInertialAuxV α β γ u
    (hybridInertialStepY C hneC hclC hconvC Q hneQ hclQ hconvQ A S lam ρ δ u) n - xStar),
    norm_nonneg (u n - xStar)]

end StepBounds

section InertialBound

variable {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]

/-- **Inertial squared-norm bound \eqref{3.21}**:
$\|u_n - p\|^2 \le \|x_n - p\|^2 + 2 \varepsilon_n \|u_n - p\|$. -/
theorem norm_inertialExtrapolate_sub_sq_le {θ : ℝ} (hθ : 0 ≤ θ) {ε : ℕ → ℝ}
    (hε : ∀ n, 0 ≤ ε n) (x : ℕ → H₁) (p : H₁) (n : ℕ) :
    ‖inertialExtrapolate θ ε x n - p‖ ^ 2 ≤
      ‖x n - p‖ ^ 2 + 2 * ε n * ‖inertialExtrapolate θ ε x n - p‖ := by
  set u := inertialExtrapolate θ ε x n
  have hsplit : u - p = (x n - p) + inertialTheta θ ε x n • (x n - x (n - 1)) := by
    dsimp only [u]
    rw [inertialExtrapolate_apply]
    abel
  have h1 := norm_add_sq_le_add_two_inner (x n - p) (inertialTheta θ ε x n • (x n - x (n - 1)))
  rw [← hsplit, inner_smul_left, RCLike.conj_to_real] at h1
  have hcs : inner ℝ (x n - x (n - 1)) (u - p) ≤ ‖x n - x (n - 1)‖ * ‖u - p‖ :=
    real_inner_le_norm _ _
  have hθ0 : 0 ≤ inertialTheta θ ε x n := inertialTheta_nonneg hθ hε x n
  have hθeps : inertialTheta θ ε x n * ‖x n - x (n - 1)‖ ≤ ε n :=
    inertialTheta_mul_norm_le θ hε x n
  nlinarith [norm_nonneg (u - p)]

end InertialBound

section BoundednessLemma

variable {H₁ H₂ : Type*}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- **Lemma 6 (`\label{lem6}`, `\eqref{3.10}`)**: If $S : H_1 \to H_1$ is $k$-demicontractive,
$g : H_1 \to H_1$ is a $c$-contraction ($0 \le c < 1$), and
$x^* \in \mathrm{Fix}(S) \cap \mathrm{SFP}(C, Q)$, then the sequence $\{\|x_n - x^*\|\}$
generated by Algorithm 1 is bounded. -/
theorem bounded_norm_sub_of_hybridInertialSeq {C : Set H₁} (hneC : C.Nonempty) (hclC : IsClosed C)
    (hconvC : Convex ℝ C) {Q : Set H₂} (hneQ : Q.Nonempty) (hclQ : IsClosed Q)
    (hconvQ : Convex ℝ Q) (A : H₁ →L[ℝ] H₂) {k : ℝ} {S : H₁ → H₁}
    (hS : IsDemicontractiveMap Set.univ k S) {c : ℝ} {g : H₁ → H₁} (hc₀ : 0 ≤ c) (hc₁ : c < 1)
    (hg : ∀ x y, ‖g x - g y‖ ≤ c * ‖x - y‖) (x₀ x₁ : H₁) {θ lam : ℝ} (hθ : 0 ≤ θ)
    (hlam : lam ∈ Set.Ioo 0 (1 - k)) {ε ρ α β γ δ : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n)
    (hc2 : Tendsto (fun n ↦ ε n / α n) atTop (𝓝 0)) (hρ₀ : ∀ n, 0 ≤ ρ n)
    (hρ₄ : ∀ n, ρ n ≤ 4) (hα₀ : ∀ n, 0 < α n) (hα₁ : ∀ n, α n < 1) (hβ₀ : ∀ n, 0 ≤ β n)
    (hγ₀ : ∀ n, 0 ≤ γ n) (hsum : ∀ n, α n + β n + γ n = 1) (hδ₀ : ∀ n, 0 ≤ δ n)
    (hδ₁ : ∀ n, δ n ≤ 1) {xStar : H₁}
    (hxStar : xStar ∈ fixedPointsOn Set.univ S ∩ sfpSet C Q A) :
    ∃ B : ℝ, ∀ n : ℕ,
      ‖hybridInertialSeq C hneC hclC hconvC Q hneQ hclQ hconvQ A S g x₀ x₁
        θ lam ε ρ α β γ δ n - xStar‖ ≤ B := by
  set x := hybridInertialSeq C hneC hclC hconvC Q hneQ hclQ hconvQ A S g x₀ x₁
    θ lam ε ρ α β γ δ
  set u := inertialExtrapolate θ ε x
  set y := hybridInertialStepY C hneC hclC hconvC Q hneQ hclQ hconvQ A S lam ρ δ u
  set v := hybridInertialAuxV α β γ u y
  have hbdd_ratio : BddAbove (Set.range (fun n ↦ ε n / α n)) :=
    hc2.isBoundedUnder_le.bddAbove_range
  obtain ⟨M₀, hM₀⟩ := hbdd_ratio
  set M : ℝ := max 1 M₀
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 M₀)
  have hε_le : ∀ n, ε n ≤ α n * M := by
    intro n
    have hdiv : ε n / α n ≤ M := (hM₀ (mem_range_self n)).trans (le_max_right 1 M₀)
    have hmul := (div_le_iff₀ (hα₀ n)).mp hdiv
    linarith [mul_comm M (α n)]
  set M₁ : ℝ := max ‖x 1 - xStar‖ ((‖g xStar - xStar‖ + M) / (1 - c))
  have hstep : ∀ m : ℕ,
      ‖x (m + 2) - xStar‖ ≤
        (1 - α (m + 1) * (1 - c)) * ‖x (m + 1) - xStar‖ +
          α (m + 1) * (1 - c) * ((‖g xStar - xStar‖ + M) / (1 - c)) := by
    intro m
    have hrec : x (m + 2) = α (m + 1) • g (x (m + 1)) + (1 - α (m + 1)) • v (m + 1) :=
      hybridInertialSeq_add_two_eq_auxV C hneC hclC hconvC Q hneQ hclQ hconvQ A S g x₀ x₁
        θ lam ε ρ α β γ δ (hα₁ (m + 1)).ne
    have h1α : 0 ≤ 1 - α (m + 1) := sub_nonneg.mpr (hα₁ (m + 1)).le
    have hαp : 0 ≤ α (m + 1) := (hα₀ (m + 1)).le
    have hsplit :
        x (m + 2) - xStar =
          α (m + 1) • (g (x (m + 1)) - xStar) + (1 - α (m + 1)) • (v (m + 1) - xStar) := by
      rw [hrec, smul_sub, smul_sub]
      have hcx : α (m + 1) • xStar + (1 - α (m + 1)) • xStar = xStar := by
        rw [← add_smul, add_sub_cancel, one_smul]
      calc α (m + 1) • g (x (m + 1)) + (1 - α (m + 1)) • v (m + 1) - xStar
          = α (m + 1) • g (x (m + 1)) + (1 - α (m + 1)) • v (m + 1) -
              (α (m + 1) • xStar + (1 - α (m + 1)) • xStar) := by rw [hcx]
        _ = α (m + 1) • g (x (m + 1)) - α (m + 1) • xStar +
              ((1 - α (m + 1)) • v (m + 1) - (1 - α (m + 1)) • xStar) := by abel
    have htri :
        ‖x (m + 2) - xStar‖ ≤
          α (m + 1) * ‖g (x (m + 1)) - xStar‖ + (1 - α (m + 1)) * ‖v (m + 1) - xStar‖ := by
      calc ‖x (m + 2) - xStar‖
          ≤ ‖α (m + 1) • (g (x (m + 1)) - xStar)‖ +
              ‖(1 - α (m + 1)) • (v (m + 1) - xStar)‖ := by
            rw [hsplit]
            exact norm_add_le _ _
        _ = α (m + 1) * ‖g (x (m + 1)) - xStar‖ + (1 - α (m + 1)) * ‖v (m + 1) - xStar‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hαp, Real.norm_of_nonneg h1α]
    have hg_bound : ‖g (x (m + 1)) - xStar‖ ≤ c * ‖x (m + 1) - xStar‖ + ‖g xStar - xStar‖ := by
      have htri1 : ‖g (x (m + 1)) - xStar‖ ≤ ‖g (x (m + 1)) - g xStar‖ + ‖g xStar - xStar‖ := by
        simpa using norm_add_le (g (x (m + 1)) - g xStar) (g xStar - xStar)
      linarith [hg (x (m + 1)) xStar]
    have hv_bound : ‖v (m + 1) - xStar‖ ≤ ‖u (m + 1) - xStar‖ :=
      norm_hybridInertialAuxV_sub_le hneC hclC hconvC hneQ hclQ hconvQ A hS hlam
        hρ₀ hρ₄ hα₁ hβ₀ hγ₀ hsum hδ₀ hδ₁ u hxStar (m + 1)
    have hu_bound : ‖u (m + 1) - xStar‖ ≤ ‖x (m + 1) - xStar‖ + ε (m + 1) := by
      have htri1 :
          ‖u (m + 1) - xStar‖ ≤
            ‖x (m + 1) - xStar‖ + ‖inertialTheta θ ε x (m + 1) • (x (m + 1) - x m)‖ := by
        have heq :
            u (m + 1) - xStar =
              (x (m + 1) - xStar) + inertialTheta θ ε x (m + 1) • (x (m + 1) - x m) := by
          dsimp only [u]
          rw [inertialExtrapolate_apply, Nat.add_sub_cancel]
          abel
        rw [heq]
        exact norm_add_le _ _
      rw [norm_smul, Real.norm_of_nonneg (inertialTheta_nonneg hθ hε x (m + 1))] at htri1
      have hth := inertialTheta_mul_norm_le θ hε x (m + 1)
      rw [Nat.add_sub_cancel] at hth
      linarith
    have h1c : 1 - c ≠ 0 := (sub_pos.mpr hc₁).ne'
    have hεm : ε (m + 1) ≤ α (m + 1) * M := hε_le (m + 1)
    have hαc_id :
        α (m + 1) * (1 - c) * ((‖g xStar - xStar‖ + M) / (1 - c)) =
          α (m + 1) * ‖g xStar - xStar‖ + α (m + 1) * M := by
      field_simp
    calc ‖x (m + 2) - xStar‖
        ≤ α (m + 1) * (c * ‖x (m + 1) - xStar‖ + ‖g xStar - xStar‖) +
            (1 - α (m + 1)) * (‖x (m + 1) - xStar‖ + ε (m + 1)) := by
          nlinarith
      _ ≤ (1 - α (m + 1) * (1 - c)) * ‖x (m + 1) - xStar‖ +
            α (m + 1) * ‖g xStar - xStar‖ + α (m + 1) * M := by
          nlinarith [hε (m + 1)]
      _ = (1 - α (m + 1) * (1 - c)) * ‖x (m + 1) - xStar‖ +
            α (m + 1) * (1 - c) * ((‖g xStar - xStar‖ + M) / (1 - c)) := by
          linarith
  have hind : ∀ m : ℕ, ‖x (m + 1) - xStar‖ ≤ M₁ := by
    intro m
    induction m with
    | zero => exact le_max_left _ _
    | succ m ih =>
      have h1c : 0 < 1 - c := sub_pos.mpr hc₁
      have hαc0 : 0 ≤ α (m + 1) * (1 - c) := mul_nonneg (hα₀ (m + 1)).le h1c.le
      have hαc1 : α (m + 1) * (1 - c) ≤ 1 := by nlinarith [hα₁ (m + 1)]
      have hM₁_rhs : (‖g xStar - xStar‖ + M) / (1 - c) ≤ M₁ := le_max_right _ _
      calc ‖x (m + 2) - xStar‖
          ≤ (1 - α (m + 1) * (1 - c)) * ‖x (m + 1) - xStar‖ +
              α (m + 1) * (1 - c) * ((‖g xStar - xStar‖ + M) / (1 - c)) := hstep m
        _ ≤ (1 - α (m + 1) * (1 - c)) * M₁ + α (m + 1) * (1 - c) * M₁ :=
            add_le_add (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hαc1))
              (mul_le_mul_of_nonneg_left hM₁_rhs hαc0)
        _ = M₁ := by ring
  refine ⟨max ‖x 0 - xStar‖ M₁, fun n ↦ ?_⟩
  rcases n with _ | m
  · exact le_max_left _ _
  · exact (hind m).trans (le_max_right _ _)

/-- Uniform norm bounds for $x_n - x^*$, $u_n - x^*$, $v_n - x^*$, $g(x_n) - x^*$, and
$\varepsilon_n / \alpha_n$ derived from Lemma 6. -/
theorem bounded_sequences_of_hybridInertialSeq {C : Set H₁} (hneC : C.Nonempty) (hclC : IsClosed C)
    (hconvC : Convex ℝ C) {Q : Set H₂} (hneQ : Q.Nonempty) (hclQ : IsClosed Q)
    (hconvQ : Convex ℝ Q) (A : H₁ →L[ℝ] H₂) {k : ℝ} {S : H₁ → H₁}
    (hS : IsDemicontractiveMap Set.univ k S) {c : ℝ} {g : H₁ → H₁} (hc₀ : 0 ≤ c) (hc₁ : c < 1)
    (hg : ∀ x y, ‖g x - g y‖ ≤ c * ‖x - y‖) (x₀ x₁ : H₁) {θ lam : ℝ} (hθ : 0 ≤ θ)
    (hlam : lam ∈ Set.Ioo 0 (1 - k)) {ε ρ α β γ δ : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n)
    (hc2 : Tendsto (fun n ↦ ε n / α n) atTop (𝓝 0)) (hρ₀ : ∀ n, 0 ≤ ρ n)
    (hρ₄ : ∀ n, ρ n ≤ 4) (hα₀ : ∀ n, 0 < α n) (hα₁ : ∀ n, α n < 1) (hβ₀ : ∀ n, 0 ≤ β n)
    (hγ₀ : ∀ n, 0 ≤ γ n) (hsum : ∀ n, α n + β n + γ n = 1) (hδ₀ : ∀ n, 0 ≤ δ n)
    (hδ₁ : ∀ n, δ n ≤ 1) {xStar : H₁}
    (hxStar : xStar ∈ fixedPointsOn Set.univ S ∩ sfpSet C Q A) :
    let x := hybridInertialSeq C hneC hclC hconvC Q hneQ hclQ hconvQ A S g x₀ x₁
      θ lam ε ρ α β γ δ
    let u := inertialExtrapolate θ ε x
    let y := hybridInertialStepY C hneC hclC hconvC Q hneQ hclQ hconvQ A S lam ρ δ u
    let v := hybridInertialAuxV α β γ u y
    ∃ Bx Bu Bg Bε : ℝ,
      0 ≤ Bx ∧ 0 ≤ Bu ∧ 0 ≤ Bg ∧ 1 ≤ Bε ∧
      (∀ n, ‖x n - xStar‖ ≤ Bx) ∧
      (∀ n, ‖u n - xStar‖ ≤ Bu) ∧
      (∀ n, ‖v n - xStar‖ ≤ Bu) ∧
      (∀ n, ‖g (x n) - xStar‖ ≤ Bg) ∧
      (∀ n, ε n / α n ≤ Bε) := by
  dsimp only
  set x := hybridInertialSeq C hneC hclC hconvC Q hneQ hclQ hconvQ A S g x₀ x₁
    θ lam ε ρ α β γ δ
  set u := inertialExtrapolate θ ε x
  set y := hybridInertialStepY C hneC hclC hconvC Q hneQ hclQ hconvQ A S lam ρ δ u
  set v := hybridInertialAuxV α β γ u y
  obtain ⟨Bx, hBx⟩ := bounded_norm_sub_of_hybridInertialSeq hneC hclC hconvC hneQ hclQ hconvQ
    A hS hc₀ hc₁ hg x₀ x₁ hθ hlam hε hc2 hρ₀ hρ₄ hα₀ hα₁ hβ₀ hγ₀ hsum hδ₀ hδ₁ hxStar
  have hBx0 : 0 ≤ Bx := (norm_nonneg _).trans (hBx 0)
  obtain ⟨Mε, hMε⟩ := hc2.isBoundedUnder_le.bddAbove_range
  set Bε : ℝ := max 1 Mε
  have hBε1 : 1 ≤ Bε := le_max_left 1 Mε
  have hratio : ∀ n, ε n / α n ≤ Bε := fun n ↦ (hMε (mem_range_self n)).trans (le_max_right 1 Mε)
  have hε_le : ∀ n, ε n ≤ Bε := fun n ↦ by
    have h1 := (div_le_iff₀ (hα₀ n)).mp (hratio n)
    have h2 : ε n ≤ α n * Bε := by linarith [mul_comm Bε (α n)]
    nlinarith [hα₁ n]
  set Bu : ℝ := Bx + Bε
  have hBu0 : 0 ≤ Bu := by linarith
  have hBu : ∀ n, ‖u n - xStar‖ ≤ Bu := fun n ↦ by
    have htri1 :
        ‖u n - xStar‖ ≤
          ‖x n - xStar‖ + ‖inertialTheta θ ε x n • (x n - x (n - 1))‖ := by
      have heq :
          u n - xStar =
            (x n - xStar) + inertialTheta θ ε x n • (x n - x (n - 1)) := by
        dsimp only [u]
        rw [inertialExtrapolate_apply]
        abel
      rw [heq]
      exact norm_add_le _ _
    rw [norm_smul, Real.norm_of_nonneg (inertialTheta_nonneg hθ hε x n)] at htri1
    linarith [hBx n, hε_le n, inertialTheta_mul_norm_le θ hε x n]
  have hBv : ∀ n, ‖v n - xStar‖ ≤ Bu := fun n ↦
    (norm_hybridInertialAuxV_sub_le hneC hclC hconvC hneQ hclQ hconvQ A hS hlam
      hρ₀ hρ₄ hα₁ hβ₀ hγ₀ hsum hδ₀ hδ₁ u hxStar n).trans (hBu n)
  set Bg : ℝ := c * Bx + ‖g xStar - xStar‖
  have hBg0 : 0 ≤ Bg := by positivity
  have hBg : ∀ n, ‖g (x n) - xStar‖ ≤ Bg := fun n ↦ by
    have htri1 : ‖g (x n) - xStar‖ ≤ ‖g (x n) - g xStar‖ + ‖g xStar - xStar‖ := by
      simpa using norm_add_le (g (x n) - g xStar) (g xStar - xStar)
    have hlip := hg (x n) xStar
    nlinarith [hBx n]
  exact ⟨Bx, Bu, Bg, Bε, hBx0, hBu0, hBg0, hBε1, hBx, hBu, hBv, hBg, hratio⟩

end BoundednessLemma

end Papers.arxiv_2404_04309
