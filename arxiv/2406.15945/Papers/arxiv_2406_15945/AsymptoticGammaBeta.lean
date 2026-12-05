module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumeng Zhang, Xiaodan Shao, Hongyu Li,
   Bruno Clerckx, Rui Zhang, "Full-Space Wireless Sensing Enabled by Multi-Sector Intelligent
   Surfaces", arXiv:2406.15945 (v1), https://arxiv.org/abs/2406.15945. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_15945.KroneckerGamma

/-!
# Asymptotic $\Gamma_{\mathrm{S}}(\theta)$, Proposition 1 CRB, and Cross-Sector $\beta_1/\beta_2$

This module formalizes the Appendix A.1 large-$M_{\mathrm{S}}$ asymptotic nuisance-projection
factor `gammaAsympDerived` together with the Section III.A / Appendix A.1 printed-denominator
counterexample (`gammaAsympPaperPrinted_ne_gammaAsympDerived_counterexample`), the Section III.A
Proposition 1 symmetric Cramér-Rao bound reduction (`cramerRaoBoundProp1`), and the Appendix A.2
cross-sector phase and spatial-frequency difference parameters (`crossSectorBeta1`,
`crossSectorBeta2`) and Dirichlet kernel decay bound (`abs_sin_mul_div_mul_sin_le`).

## Main declarations

* `Papers.arxiv_2406_15945.gammaAsympDerived`, `gammaAsympDerived_two`,
  `gammaAsympDerived_eq_tan`, `gammaAsympDerived_eq_cleared`, `gammaAsympDerived_le_one`,
  `gammaAsympDerived_nonneg`, `gammaAsympPaperPrinted`,
  `gammaAsympPaperPrinted_ne_gammaAsympDerived_counterexample`:
  Asymptotic nuisance-projection factor $\Gamma_{\mathrm{S}}(\theta)$, Cauchy-Schwarz bounds, and
  Erratum 3 counterexample separating the derived and printed denominators.
* `Papers.arxiv_2406_15945.cramerRaoBoundProp1`, `cramerRaoBound_eq_cramerRaoBoundProp1`:
  Symmetric architecture CRB reduction in terms of probing power $e(\theta)$ and squared angle
  rate $r^2(\theta)$.
* `Papers.arxiv_2406_15945.crossSectorBeta1`, `crossSectorBeta1_eq_tan`,
  `crossSectorBeta2`, `star_rxSteeringSector_mul_rxSteeringSector_eq`,
  `crossSectorBeta2_eq_cos_mul_sin`, `abs_sin_mul_div_mul_sin_le`:
  Cross-sector steering-product factorization and Dirichlet kernel decay inequality.

## Source correspondence

* Section III.A, Proposition 1, Remark 2, Remark 3:
  symmetric CRB formula and asymptotic $\Gamma_{\mathrm{S}}(\theta)$.
* Appendix A.1,
  `\label{eq_APPEN_gamma_conclusion}`: derivation of $\Gamma_{\mathrm{S}}(\theta)$.
* Appendix A.2,
  `\label{eq_APPEN_beta21_d}`: symmetric CRB reduction and cross-sector Dirichlet kernel bound.

## Formalization Notes

* In Appendix A.1, combining `\label{eq_app_a_derivative_a}`, and
  `\label{eq_app_a_derivative_a_derivative}` yields `\label{eq_APPEN_gamma_conclusion}`
  (`gammaAsympDerived`). When clearing $4\tan^2(\pi / L)$ from the numerator and denominator of
  `\label{eq_APPEN_gamma_conclusion}` (`gammaAsympDerived_eq_cleared`), the denominator bracket is
  $\sin^2(\theta - \phi_l) + \cos^2(\theta - \phi_l)\tan^2(\pi / L) / 3$, whereas the printed
  display in `\label{eq_CRB_Gamma_APP}` and `\label{eq_APPEN_CRB_1_Gamma}`
  (`gammaAsympPaperPrinted`) writes $1 + \cos^2(\theta - \phi_l)\tan^2(\pi / L) / 3$ (replacing
  $\sin^2(\theta - \phi_l)$ by $1$). Both expressions are formalized, and
  `gammaAsympPaperPrinted_ne_gammaAsympDerived_counterexample` proves that they differ at $L = 3$,
  $\theta = \pi / 4$.
-/

@[expose] public section

namespace Papers.arxiv_2406_15945

open scoped Matrix ComplexConjugate

/-! ### Appendix A.1: Asymptotic $\Gamma_{\mathrm{S}}(\theta)$ -/

/-- Asymptotic large-$M_{\mathrm{S}}$ nuisance-projection factor $\Gamma_{\mathrm{S}}(\theta)$
obtained directly by combining the $M_{\mathrm{S}}^2$, $M_{\mathrm{S}}$, and $M_{\mathrm{S}}^3$
leading terms (well-defined without division by $\tan(\pi / 2)$ at $L = 2$, and equal for
$L \ge 3$ to the $\tan(\pi / L)$ quotient). -/
noncomputable def gammaAsympDerived (L : ℕ) (F_S : ℝ → ℕ → ℝ) (θ : ℝ) : ℝ :=
  1 -
    (∑ l ∈ Finset.Icc 1 L,
      (F_S θ l) ^ 2 * (sectorInradiusFactor L * Real.sin (θ - sectorAngle L l))) ^ 2 /
    ((∑ l ∈ Finset.Icc 1 L, (F_S θ l) ^ 2) *
      (∑ l ∈ Finset.Icc 1 L,
        (F_S θ l) ^ 2 *
          (Real.cos (θ - sectorAngle L l) ^ 2 / 12 +
            sectorInradiusFactor L ^ 2 * Real.sin (θ - sectorAngle L l) ^ 2)))

/-- Definitional expansion of `gammaAsympDerived`. -/
theorem gammaAsympDerived_def (L : ℕ) (F_S : ℝ → ℕ → ℝ) (θ : ℝ) :
    gammaAsympDerived L F_S θ =
      1 -
        (∑ l ∈ Finset.Icc 1 L,
          (F_S θ l) ^ 2 * (sectorInradiusFactor L * Real.sin (θ - sectorAngle L l))) ^ 2 /
        ((∑ l ∈ Finset.Icc 1 L, (F_S θ l) ^ 2) *
          (∑ l ∈ Finset.Icc 1 L,
            (F_S θ l) ^ 2 *
              (Real.cos (θ - sectorAngle L l) ^ 2 / 12 +
                sectorInradiusFactor L ^ 2 * Real.sin (θ - sectorAngle L l) ^ 2))) := rfl

/-- For $L = 2$, the asymptotic correlation numerator vanishes identically so
`gammaAsympDerived 2 F_S θ = 1` under the non-degeneracy hypothesis `hF`, which excludes blind
angles (`cos = 0`) and identically zero sector patterns (`F_S = 0`) where the denominator
vanishes. -/
theorem gammaAsympDerived_two (F_S : ℝ → ℕ → ℝ) (θ : ℝ)
    (hF : ∑ l ∈ Finset.Icc 1 2, (F_S θ l) ^ 2 * Real.cos (θ - sectorAngle 2 l) ^ 2 ≠ 0) :
    gammaAsympDerived 2 F_S θ = 1 := by
  unfold gammaAsympDerived
  rw [sectorInradiusFactor_two]
  have h_num :
      (∑ l ∈ Finset.Icc 1 2,
        (F_S θ l) ^ 2 * (0 * Real.sin (θ - sectorAngle 2 l))) ^ 2 = 0 := by
    simp only [zero_mul, mul_zero, Finset.sum_const_zero]
    norm_num
  have h_cos_pos :
      0 < ∑ l ∈ Finset.Icc 1 2, (F_S θ l) ^ 2 * Real.cos (θ - sectorAngle 2 l) ^ 2 :=
    lt_of_le_of_ne
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (Ne.symm hF)
  have h_den1_pos : 0 < ∑ l ∈ Finset.Icc 1 2, (F_S θ l) ^ 2 := by
    refine lt_of_lt_of_le h_cos_pos (Finset.sum_le_sum fun l _ ↦ ?_)
    exact mul_le_of_le_one_right (sq_nonneg _) (Real.cos_sq_le_one _)
  have h_den2_eq :
      (∑ l ∈ Finset.Icc 1 2,
        (F_S θ l) ^ 2 *
          (Real.cos (θ - sectorAngle 2 l) ^ 2 / 12 +
            0 ^ 2 * Real.sin (θ - sectorAngle 2 l) ^ 2)) =
        (∑ l ∈ Finset.Icc 1 2, (F_S θ l) ^ 2 * Real.cos (θ - sectorAngle 2 l) ^ 2) / 12 := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  have h_den2_pos :
      0 < ∑ l ∈ Finset.Icc 1 2,
        (F_S θ l) ^ 2 *
          (Real.cos (θ - sectorAngle 2 l) ^ 2 / 12 +
            0 ^ 2 * Real.sin (θ - sectorAngle 2 l) ^ 2) := by
    rw [h_den2_eq]
    exact div_pos h_cos_pos (by norm_num)
  have h_den_pos :
      0 < (∑ l ∈ Finset.Icc 1 2, (F_S θ l) ^ 2) *
        (∑ l ∈ Finset.Icc 1 2,
          (F_S θ l) ^ 2 *
            (Real.cos (θ - sectorAngle 2 l) ^ 2 / 12 +
              0 ^ 2 * Real.sin (θ - sectorAngle 2 l) ^ 2)) :=
    mul_pos h_den1_pos h_den2_pos
  rw [h_num, zero_div, sub_zero]

/-- For $L \ge 3$, `gammaAsympDerived` equals the $\tan(\pi / L)$ asymptotic ratio with strictly
positive $\tan(\pi / L)$. -/
theorem gammaAsympDerived_eq_tan {L : ℕ} (hL : 3 ≤ L) (F_S : ℝ → ℕ → ℝ) (θ : ℝ) :
    gammaAsympDerived L F_S θ =
      1 -
        (∑ l ∈ Finset.Icc 1 L,
          (F_S θ l) ^ 2 *
            (Real.sin (θ - sectorAngle L l) / (2 * Real.tan (Real.pi / (L : ℝ))))) ^ 2 /
        ((∑ l ∈ Finset.Icc 1 L, (F_S θ l) ^ 2) *
          (∑ l ∈ Finset.Icc 1 L,
            (F_S θ l) ^ 2 *
              (Real.cos (θ - sectorAngle L l) ^ 2 / 12 +
                Real.sin (θ - sectorAngle L l) ^ 2 /
                  (4 * Real.tan (Real.pi / (L : ℝ)) ^ 2)))) := by
  unfold gammaAsympDerived
  rw [sectorInradiusFactor_eq_one_div_two_tan hL]
  congr 2
  · congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  · congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring

/-- Clearing the common factor $4 \tan^2(\pi / L) > 0$ from the numerator and denominator of
`gammaAsympDerived` for $L \ge 3$ produces the cleared denominator bracket
$\sin^2(\theta - \phi_l) + \cos^2(\theta - \phi_l) \tan^2(\pi / L) / 3$. -/
theorem gammaAsympDerived_eq_cleared {L : ℕ} (hL : 3 ≤ L) (F_S : ℝ → ℕ → ℝ) (θ : ℝ) :
    gammaAsympDerived L F_S θ =
      1 -
        (∑ l ∈ Finset.Icc 1 L, (F_S θ l) ^ 2 * Real.sin (θ - sectorAngle L l)) ^ 2 /
        ((∑ l ∈ Finset.Icc 1 L, (F_S θ l) ^ 2) *
          (∑ l ∈ Finset.Icc 1 L,
            (F_S θ l) ^ 2 *
              (Real.sin (θ - sectorAngle L l) ^ 2 +
                Real.cos (θ - sectorAngle L l) ^ 2 * Real.tan (Real.pi / (L : ℝ)) ^ 2 / 3))) := by
  rw [gammaAsympDerived_eq_tan hL]
  set t : ℝ := Real.tan (Real.pi / (L : ℝ))
  have htan : t ≠ 0 := (tan_pi_div_pos hL).ne'
  have ht4 : 4 * t ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 htan)
  have h_num :
      (∑ l ∈ Finset.Icc 1 L, (F_S θ l) ^ 2 * (Real.sin (θ - sectorAngle L l) / (2 * t))) ^ 2 =
        (∑ l ∈ Finset.Icc 1 L, (F_S θ l) ^ 2 * Real.sin (θ - sectorAngle L l)) ^ 2 /
          (4 * t ^ 2) := by
    have h_sum :
        (∑ l ∈ Finset.Icc 1 L, (F_S θ l) ^ 2 * (Real.sin (θ - sectorAngle L l) / (2 * t))) =
          (∑ l ∈ Finset.Icc 1 L, (F_S θ l) ^ 2 * Real.sin (θ - sectorAngle L l)) / (2 * t) := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    rw [h_sum, div_pow]
    congr 1
    ring
  have h_den :
      (∑ l ∈ Finset.Icc 1 L,
        (F_S θ l) ^ 2 *
          (Real.cos (θ - sectorAngle L l) ^ 2 / 12 +
            Real.sin (θ - sectorAngle L l) ^ 2 / (4 * t ^ 2))) =
      (∑ l ∈ Finset.Icc 1 L,
        (F_S θ l) ^ 2 *
          (Real.sin (θ - sectorAngle L l) ^ 2 +
            Real.cos (θ - sectorAngle L l) ^ 2 * t ^ 2 / 3)) / (4 * t ^ 2) := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    field_simp [htan]
    ring
  rw [h_num, h_den, mul_div_assoc', div_div_div_cancel_right₀ ht4]

/-- The asymptotic factor `gammaAsympDerived` never exceeds $1$:
$\Gamma_{\mathrm{S}}(\theta) \le 1$. -/
theorem gammaAsympDerived_le_one (L : ℕ) (F_S : ℝ → ℕ → ℝ) (θ : ℝ) :
    gammaAsympDerived L F_S θ ≤ 1 := by
  unfold gammaAsympDerived
  refine sub_le_self 1 (div_nonneg (sq_nonneg _) ?_)
  refine mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) ?_)
  positivity

/-- By the Cauchy-Schwarz inequality on the
$\mathrm{sectorInradiusFactor}(L)^2 \sin^2(\theta - \phi_l)$ component of the denominator, the
asymptotic factor `gammaAsympDerived` is always non-negative:
$0 \le \Gamma_{\mathrm{S}}(\theta)$. -/
theorem gammaAsympDerived_nonneg (L : ℕ) (F_S : ℝ → ℕ → ℝ) (θ : ℝ) :
    0 ≤ gammaAsympDerived L F_S θ := by
  unfold gammaAsympDerived
  rw [sub_nonneg]
  set S : Finset ℕ := Finset.Icc 1 L
  set r : ℝ := sectorInradiusFactor L
  have h_cs :
      (∑ l ∈ S, (F_S θ l) ^ 2 * (r * Real.sin (θ - sectorAngle L l))) ^ 2 ≤
        (∑ l ∈ S, (F_S θ l) ^ 2) *
          (∑ l ∈ S, (F_S θ l) ^ 2 * (r ^ 2 * Real.sin (θ - sectorAngle L l) ^ 2)) := by
    let a : S → ℝ := fun l ↦ F_S θ l.1
    let b : S → ℝ := fun l ↦ F_S θ l.1 * (r * Real.sin (θ - sectorAngle L l.1))
    have h_ab := sum_mul_sq_le_sum_sq_mul_sum_sq a b
    have h1 : (∑ l : S, a l * b l) =
        ∑ l ∈ S, (F_S θ l) ^ 2 * (r * Real.sin (θ - sectorAngle L l)) := by
      rw [← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      dsimp [a, b]; ring
    have h2 : (∑ l : S, (a l) ^ 2) = ∑ l ∈ S, (F_S θ l) ^ 2 := by
      rw [← Finset.sum_coe_sort S]
    have h3 : (∑ l : S, (b l) ^ 2) =
        ∑ l ∈ S, (F_S θ l) ^ 2 * (r ^ 2 * Real.sin (θ - sectorAngle L l) ^ 2) := by
      rw [← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      dsimp [b]; ring
    rw [h1, h2, h3] at h_ab
    exact h_ab
  have h_mono :
      (∑ l ∈ S, (F_S θ l) ^ 2) *
        (∑ l ∈ S, (F_S θ l) ^ 2 * (r ^ 2 * Real.sin (θ - sectorAngle L l) ^ 2)) ≤
      (∑ l ∈ S, (F_S θ l) ^ 2) *
        (∑ l ∈ S,
          (F_S θ l) ^ 2 *
            (Real.cos (θ - sectorAngle L l) ^ 2 / 12 +
              r ^ 2 * Real.sin (θ - sectorAngle L l) ^ 2)) := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ ?_)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    linarith [div_nonneg (sq_nonneg (Real.cos (θ - sectorAngle L l))) (by norm_num : (0 : ℝ) ≤ 12)]
  refine div_le_one_of_le₀ (le_trans h_cs h_mono) ?_
  refine mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) ?_)
  positivity

/-- Variant of the asymptotic $\Gamma_{\mathrm{S}}(\theta)$ quotient in which the
$\sin^2(\theta - \phi_l)$ term in the cleared denominator bracket
$\sin^2(\theta - \phi_l) + \cos^2(\theta - \phi_l) \tan^2(\pi / L) / 3$ is replaced by $1$. -/
noncomputable def gammaAsympPaperPrinted (L : ℕ) (F_S : ℝ → ℕ → ℝ) (θ : ℝ) : ℝ :=
  1 -
    (∑ l ∈ Finset.Icc 1 L, (F_S θ l) ^ 2 * Real.sin (θ - sectorAngle L l)) ^ 2 /
    ((∑ l ∈ Finset.Icc 1 L, (F_S θ l) ^ 2) *
      (∑ l ∈ Finset.Icc 1 L,
        (F_S θ l) ^ 2 *
          (1 + Real.cos (θ - sectorAngle L l) ^ 2 * Real.tan (Real.pi / (L : ℝ)) ^ 2 / 3)))

/-- Definitional expansion of `gammaAsympPaperPrinted`. -/
theorem gammaAsympPaperPrinted_def (L : ℕ) (F_S : ℝ → ℕ → ℝ) (θ : ℝ) :
    gammaAsympPaperPrinted L F_S θ =
      1 -
        (∑ l ∈ Finset.Icc 1 L, (F_S θ l) ^ 2 * Real.sin (θ - sectorAngle L l)) ^ 2 /
        ((∑ l ∈ Finset.Icc 1 L, (F_S θ l) ^ 2) *
          (∑ l ∈ Finset.Icc 1 L,
            (F_S θ l) ^ 2 *
               (1 + Real.cos (θ - sectorAngle L l) ^ 2 *
                Real.tan (Real.pi / (L : ℝ)) ^ 2 / 3))) := rfl

/-- Concrete witness showing that `gammaAsympPaperPrinted` and `gammaAsympDerived` do not coincide:
for $L = 3$ and $\theta = \pi / 4$ (where only sector $l = 3$ is illuminated under the half-space
isotropic antenna pattern $F_{\mathrm{S}}(\theta, 3) = \sqrt{2}$), $\theta - \phi_3 = \pi / 12 -
2\pi$ has $0 < \sin^2(\theta - \phi_3) < 1$, making the two expressions strictly unequal. -/
theorem gammaAsympPaperPrinted_ne_gammaAsympDerived_counterexample :
    let F_S : ℝ → ℕ → ℝ := fun _ l ↦ if l = 3 then Real.sqrt 2 else 0
    gammaAsympPaperPrinted 3 F_S (Real.pi / 4) ≠
      gammaAsympDerived 3 F_S (Real.pi / 4) := by
  intro F_S
  have h_angle : Real.pi / 4 - sectorAngle 3 3 = Real.pi / 12 - 2 * Real.pi := by
    rw [sectorAngle_def]; push_cast; ring
  have h_sin_eq : Real.sin (Real.pi / 4 - sectorAngle 3 3) = Real.sin (Real.pi / 12) := by
    rw [h_angle, Real.sin_sub_two_pi]
  have h_cos_eq : Real.cos (Real.pi / 4 - sectorAngle 3 3) = Real.cos (Real.pi / 12) := by
    rw [h_angle, Real.cos_sub_two_pi]
  have h_sin_pos : 0 < Real.sin (Real.pi / 12) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have h_cos_pos : 0 < Real.cos (Real.pi / 12) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h_tan3 : Real.tan (Real.pi / ((3 : ℕ) : ℝ)) = Real.sqrt 3 := by
    simp
  have h_sum_single : ∀ g : ℕ → ℝ,
      (∑ l ∈ Finset.Icc 1 3, (F_S (Real.pi / 4) l) ^ 2 * g l) = 2 * g 3 := by
    intro g
    have h_icc : (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} := by decide
    rw [h_icc]
    simp [F_S]
  have h_sum_fs : (∑ l ∈ Finset.Icc 1 3, (F_S (Real.pi / 4) l) ^ 2) = 2 := by
    have h1 := h_sum_single (fun _ ↦ 1)
    simpa only [mul_one] using h1
  rw [gammaAsympDerived_eq_cleared (by decide : 3 ≤ 3) F_S (Real.pi / 4)]
  unfold gammaAsympPaperPrinted
  rw [h_sum_fs, h_sum_single (fun l ↦ Real.sin (Real.pi / 4 - sectorAngle 3 l)),
    h_sum_single (fun l ↦ 1 + Real.cos (Real.pi / 4 - sectorAngle 3 l) ^ 2 *
      Real.tan (Real.pi / ((3 : ℕ) : ℝ)) ^ 2 / 3),
    h_sum_single (fun l ↦ Real.sin (Real.pi / 4 - sectorAngle 3 l) ^ 2 +
      Real.cos (Real.pi / 4 - sectorAngle 3 l) ^ 2 *
        Real.tan (Real.pi / ((3 : ℕ) : ℝ)) ^ 2 / 3)]
  rw [h_sin_eq, h_cos_eq, h_tan3, Real.sq_sqrt (by norm_num)]
  set s2 : ℝ := Real.sin (Real.pi / 12) ^ 2
  set c2 : ℝ := Real.cos (Real.pi / 12) ^ 2
  have hs2_pos : 0 < s2 := sq_pos_of_pos h_sin_pos
  have hc2_pos : 0 < c2 := sq_pos_of_pos h_cos_pos
  have hs2_add_c2 : s2 + c2 = 1 := Real.sin_sq_add_cos_sq (Real.pi / 12)
  intro h_eq
  have h_d1_pos : 0 < 2 * (2 * (1 + c2 * 3 / 3)) := by positivity
  have h_d2_pos : 0 < 2 * (2 * (s2 + c2 * 3 / 3)) := by positivity
  have h_frac :
      (2 * Real.sin (Real.pi / 12)) ^ 2 / (2 * (2 * (1 + c2 * 3 / 3))) =
        (2 * Real.sin (Real.pi / 12)) ^ 2 / (2 * (2 * (s2 + c2 * 3 / 3))) := by
    linarith
  have h_num_pos : 0 < (2 * Real.sin (Real.pi / 12)) ^ 2 := by positivity
  rw [div_eq_div_iff h_d1_pos.ne' h_d2_pos.ne'] at h_frac
  have h_den_eq : 2 * (2 * (1 + c2 * 3 / 3)) = 2 * (2 * (s2 + c2 * 3 / 3)) :=
    mul_left_cancel₀ h_num_pos.ne' (by linarith)
  linarith

/-! ### Section III.A & Appendix A.2: Proposition 1 and Cross-Sector Dirichlet Decay Bound -/

/-- Simplified Cramér-Rao bound
$\mathrm{CRB}(\theta) = \frac{\sigma^2}{4 |\alpha|^2 \Gamma(\theta)} [e(\theta) r^2(\theta)]^{-1}$
for symmetric multi-sector IS and sensor architectures in terms of probing power $e(\theta)$ and
squared angle rate $r^2(\theta)$. -/
noncomputable def cramerRaoBoundProp1 (σ_sq : ℝ) (α : ℂ) (Γ e_val r_sq_val : ℝ) : ℝ :=
  (σ_sq / (4 * ‖α‖ ^ 2 * Γ)) * (e_val * r_sq_val)⁻¹

/-- Definitional expansion of `cramerRaoBoundProp1`. -/
theorem cramerRaoBoundProp1_def (σ_sq : ℝ) (α : ℂ) (Γ e_val r_sq_val : ℝ) :
    cramerRaoBoundProp1 σ_sq α Γ e_val r_sq_val =
      (σ_sq / (4 * ‖α‖ ^ 2 * Γ)) * (e_val * r_sq_val)⁻¹ := rfl

/-- Under symmetric IS and sensor array architectures sharing common factor $\Gamma(\theta)$ where
both the transmit-weighted receive-derivative term and the transmit-derivative receive-norm term
equal $e(\theta) r^2(\theta)$, the Kronecker-factored CRB reduces identically to
`cramerRaoBoundProp1`. -/
theorem cramerRaoBound_eq_cramerRaoBoundProp1 (σ_sq P_tr : ℝ) (α : ℂ) (L M : ℕ)
    (F : ℝ → ℕ → ℝ) (θ Γ : ℝ) :
    (σ_sq / (2 * ‖α‖ ^ 2)) *
      (probingPowerExact P_tr L M F θ * angleRateSqExact L M F θ * Γ +
        angleRateSqExact L M F θ * probingPowerExact P_tr L M F θ * Γ)⁻¹ =
    cramerRaoBoundProp1 σ_sq α Γ (probingPowerExact P_tr L M F θ) (angleRateSqExact L M F θ) := by
  unfold cramerRaoBoundProp1
  set e_val := probingPowerExact P_tr L M F θ
  set r_sq := angleRateSqExact L M F θ
  have h_sum : e_val * r_sq * Γ + r_sq * e_val * Γ = (2 * Γ) * (e_val * r_sq) := by ring
  rw [h_sum, mul_inv]
  ring

/-- Cross-sector center phase-difference parameter
$\beta_1 = (\cos(\theta - \phi_{l_1}) - \cos(\theta - \phi_{l_2})) \frac{\cot(\pi / L)}{2}$ between
sectors $l_1$ and $l_2$ (equal for $L \ge 3$ to
$\frac{\cos(\theta - \phi_{l_1}) - \cos(\theta - \phi_{l_2})}{2 \tan(\pi / L)}$). -/
noncomputable def crossSectorBeta1 (L l₁ l₂ : ℕ) (θ : ℝ) : ℝ :=
  (Real.cos (θ - sectorAngle L l₁) - Real.cos (θ - sectorAngle L l₂)) * sectorInradiusFactor L

/-- Definitional expansion of `crossSectorBeta1`. -/
theorem crossSectorBeta1_def (L l₁ l₂ : ℕ) (θ : ℝ) :
    crossSectorBeta1 L l₁ l₂ θ =
      (Real.cos (θ - sectorAngle L l₁) - Real.cos (θ - sectorAngle L l₂)) *
        sectorInradiusFactor L := rfl

/-- For $L \ge 3$, `crossSectorBeta1` equals
$\frac{\cos(\theta - \phi_{l_1}) - \cos(\theta - \phi_{l_2})}{2 \tan(\pi / L)}$. -/
theorem crossSectorBeta1_eq_tan {L : ℕ} (hL : 3 ≤ L) (l₁ l₂ : ℕ) (θ : ℝ) :
    crossSectorBeta1 L l₁ l₂ θ =
      (Real.cos (θ - sectorAngle L l₁) - Real.cos (θ - sectorAngle L l₂)) /
        (2 * Real.tan (Real.pi / (L : ℝ))) := by
  rw [crossSectorBeta1_def, sectorInradiusFactor_eq_one_div_two_tan hL, mul_one_div]

/-- Cross-sector spatial frequency difference parameter
$\beta_2 = \frac{\sin(\theta - \phi_{l_1}) - \sin(\theta - \phi_{l_2})}{2}$ governing the Dirichlet
kernel oscillation across $m \in \{0, \dots, M - 1\}$ between sectors $l_1$ and $l_2$. -/
noncomputable def crossSectorBeta2 (L l₁ l₂ : ℕ) (θ : ℝ) : ℝ :=
  (Real.sin (θ - sectorAngle L l₁) - Real.sin (θ - sectorAngle L l₂)) / 2

/-- Definitional expansion of `crossSectorBeta2`. -/
theorem crossSectorBeta2_def (L l₁ l₂ : ℕ) (θ : ℝ) :
    crossSectorBeta2 L l₁ l₂ θ =
      (Real.sin (θ - sectorAngle L l₁) - Real.sin (θ - sectorAngle L l₂)) / 2 := rfl

/-- Exact elementwise cross-sector steering product
$\overline{[\mathbf{a}_{l_1}(\theta)]_m} [\mathbf{a}_{l_2}(\theta)]_m =
\exp(-j \pi M \beta_1) \exp(-j 2 \pi [\mathbf{p}^{\mathrm{L}}_{\mathrm{S}, y}]_m \beta_2)$ in terms
of `crossSectorBeta1` and `crossSectorBeta2`. -/
theorem star_rxSteeringSector_mul_rxSteeringSector_eq (L M l₁ l₂ : ℕ) (θ : ℝ) (m : Fin M) :
    star (rxSteeringSector L M l₁ θ m) * rxSteeringSector L M l₂ θ m =
      Complex.exp (-Complex.I * (Real.pi : ℂ) * ((M : ℝ) * crossSectorBeta1 L l₁ l₂ θ)) *
        Complex.exp (-Complex.I * (2 * (Real.pi : ℂ) * localElemY M m *
          crossSectorBeta2 L l₁ l₂ θ)) := by
  rw [rxSteeringSector_eq_exp_local, rxSteeringSector_eq_exp_local]
  unfold crossSectorBeta1 crossSectorBeta2
  have h_star :
      star (Complex.exp (Complex.I * (Real.pi : ℂ) *
        ((localElemY M m : ℂ) * (Real.sin (θ - sectorAngle L l₁) : ℂ) +
          ((M : ℝ) : ℂ) * (sectorInradiusFactor L : ℂ) *
            (Real.cos (θ - sectorAngle L l₁) : ℂ)))) =
      Complex.exp (-Complex.I * (Real.pi : ℂ) *
        ((localElemY M m : ℂ) * (Real.sin (θ - sectorAngle L l₁) : ℂ) +
          ((M : ℝ) : ℂ) * (sectorInradiusFactor L : ℂ) *
            (Real.cos (θ - sectorAngle L l₁) : ℂ))) := by
    change (starRingEnd ℂ) (Complex.exp _) = _
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_add, Complex.conj_I, Complex.conj_ofReal]
  rw [h_star, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Sum-to-product trigonometric factorization of `crossSectorBeta2`:
$\beta_2 = \cos\left(\frac{2\theta - \phi_{l_1} - \phi_{l_2}}{2}\right)
\sin\left(\frac{\phi_{l_2} - \phi_{l_1}}{2}\right)$. -/
theorem crossSectorBeta2_eq_cos_mul_sin (L l₁ l₂ : ℕ) (θ : ℝ) :
    crossSectorBeta2 L l₁ l₂ θ =
      Real.cos ((2 * θ - sectorAngle L l₁ - sectorAngle L l₂) / 2) *
        Real.sin ((sectorAngle L l₂ - sectorAngle L l₁) / 2) := by
  unfold crossSectorBeta2
  set u : ℝ := (2 * θ - sectorAngle L l₁ - sectorAngle L l₂) / 2
  set v : ℝ := (sectorAngle L l₂ - sectorAngle L l₁) / 2
  have h1 : θ - sectorAngle L l₁ = u + v := by dsimp [u, v]; ring
  have h2 : θ - sectorAngle L l₂ = u - v := by dsimp [u, v]; ring
  rw [h1, h2, Real.sin_add, Real.sin_sub]
  ring

/-- Cross-sector Dirichlet kernel decay bound: for $M > 0$ and $0 < |\beta_2| < 1$,
$\left|\frac{\sin(M \pi \beta_2)}{M \sin(\pi \beta_2)}\right| \le
\frac{1}{M \sin(\pi |\beta_2|)}$. -/
theorem abs_sin_mul_div_mul_sin_le (M : ℕ) (hM : 0 < M) (β₂ : ℝ)
    (hβ_pos : 0 < |β₂|) (hβ_lt : |β₂| < 1) :
    |Real.sin ((M : ℝ) * Real.pi * β₂) / ((M : ℝ) * Real.sin (Real.pi * β₂))| ≤
      1 / ((M : ℝ) * Real.sin (Real.pi * |β₂|)) := by
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have h_sin_pos : 0 < Real.sin (Real.pi * |β₂|) := by
    refine Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hβ_pos) ?_
    nlinarith [Real.pi_pos]
  have h_abs_sin : |Real.sin (Real.pi * β₂)| = Real.sin (Real.pi * |β₂|) := by
    rcases le_or_gt 0 β₂ with hβ | hβ
    · rw [abs_of_nonneg hβ, abs_of_pos ( by rwa [abs_of_nonneg hβ] at h_sin_pos )]
    · have h_neg : Real.pi * β₂ = -(Real.pi * |β₂|) := by
        rw [abs_of_neg hβ]; ring
      rw [h_neg, Real.sin_neg, abs_neg, abs_of_pos h_sin_pos]
  rw [abs_div, abs_mul, abs_of_pos hM_pos, h_abs_sin]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _)
    (mul_pos hM_pos h_sin_pos).le

end Papers.arxiv_2406_15945
