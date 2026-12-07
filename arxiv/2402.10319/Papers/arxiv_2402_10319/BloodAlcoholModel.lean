module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Om Kalthoum Wanassi, Delfim F. M. Torres,
   "Modeling Blood Alcohol Concentration Using Fractional Differential Equations Based on the
   $\psi$-Caputo Derivative", arXiv:2402.10319 (v1), https://arxiv.org/abs/2402.10319, DOI:
   https://doi.org/10.1002/mma.10002. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10319.MittagLefflerCalculus
public import Papers.arxiv_2402_10319.PsiLaplaceComplex

/-!
# $\psi$-Caputo Blood Alcohol Concentration Model and Analytical Solution

Formalizes Section 3.1 of Wanassi and Torres (`arXiv:2402.10319v1`):

- The $\psi$-Caputo blood alcohol fractional differential system Eq. (9) on both
  half-lines (`IsBloodAlcoholSolution`) and compact intervals (`IsBloodAlcoholSolutionOn`).
- The explicit analytical solution formulas Eq. (10) (`stomachAlcohol`) and Eq. (11)
  (`bloodAlcohol`), together with their closed-form bivariate Mittag-Leffler representation and
  the repaired $\psi$-convolution representation of Remark 12 (repaired Eq. (12)).
- Remark 9: conjugation equivalence between the $\psi$-Caputo blood alcohol
  system and the classical Caputo blood alcohol system.
- Remark 10: contrast between $\psi$-Caputo and $\psi$-Riemann–Liouville
  fractional derivatives of nonzero constants, explaining the pointwise initial conditions
  $A(0) = A_0$ and $B(0) = B_0$.
- Theorem 11: existence for **all** $\alpha, \beta > 0$ (including the
  higher-order regime $\alpha, \beta > 1$ used in Table 5), exact real and complex $\psi$-Laplace
  transform formulas, and Lerch uniqueness under both the full complex-$s$ $AC_\psi^n$
  $\psi$-exponential-order hypotheses (`theorem_new_uniqueness_of_isPsiAbsContOn`,
  `theorem_new_uniqueness_le_one_of_isAbsContOn`) and the weaker real-$s$ $C^1$-on-$(0, \infty)$
  variant (`theorem_new_uniqueness`, `theorem_new_uniqueness_le_one`).

## Main declarations

- `Papers.arxiv_2402_10319.IsBloodAlcoholSolution`,
  `Papers.arxiv_2402_10319.IsBloodAlcoholSolutionOn`
- `Papers.arxiv_2402_10319.stomachAlcohol`, `Papers.arxiv_2402_10319.bloodAlcohol`
- `Papers.arxiv_2402_10319.bloodAlcohol_eq_psiConvolution`
- `Papers.arxiv_2402_10319.isBloodAlcoholSolution_comp_iff`
- `Papers.arxiv_2402_10319.psiCaputoDeriv_and_psiRiemannLiouvilleDeriv_const`
- `Papers.arxiv_2402_10319.theorem_new_existence`,
  `Papers.arxiv_2402_10319.theorem_new_existence_on`
- `Papers.arxiv_2402_10319.theorem_new_psiLaplaceTransform_of_isPsiAbsContOn`,
  `Papers.arxiv_2402_10319.theorem_new_uniqueness_of_isPsiAbsContOn`,
  `Papers.arxiv_2402_10319.theorem_new_uniqueness_le_one_of_isAbsContOn`,
  `Papers.arxiv_2402_10319.theorem_new_uniqueness`,
  `Papers.arxiv_2402_10319.theorem_new_uniqueness_le_one`

## Source correspondence

* `Wanassi_Torres-accepted.tex` (`arXiv:2402.10319v1`):
  - System Eq. (9) (L343–349): `IsBloodAlcoholSolution`, `IsBloodAlcoholSolutionOn`.
  - Remark 9 (L357–362): `isBloodAlcoholSolution_comp_iff`.
  - Remark 10 (L364–376): `psiCaputoDeriv_and_psiRiemannLiouvilleDeriv_const`.
  - Theorem 11 (L378–453): `stomachAlcohol`,
    `bloodAlcohol`, `theorem_new_existence`,
    `theorem_new_psiLaplaceTransform_of_isPsiAbsContOn`,
    `theorem_new_uniqueness_of_isPsiAbsContOn`,
    `theorem_new_uniqueness_le_one_of_isAbsContOn`,
    `theorem_new_uniqueness`, `theorem_new_uniqueness_le_one`.
  - Remark 12 (repaired Eq. (12), L447–461):
    `bloodAlcohol_eq_psiConvolution`.
-/

public section

open Filter MeasureTheory PaperLib.MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2402_10319

/-! ### The $\psi$-Caputo Blood Alcohol System Eq. (9) -/

section SystemDefinitions

/-- Solution predicate for the $\psi$-Caputo blood alcohol fractional differential system
Eq. (9) on $[0, \infty)$:
$${}^C D_{0^+}^{\alpha, \psi} A(t) = -k_1 A(t), \quad A(0) = A_0,$$
$${}^C D_{0^+}^{\beta, \psi} B(t) = k_1 A(t) - k_2 B(t), \quad B(0) = B_0.$$ -/
def IsBloodAlcoholSolution (α β k₁ k₂ A₀ B₀ : ℝ) (ψ A B : ℝ → ℝ) : Prop :=
  A 0 = A₀ ∧ B 0 = B₀ ∧
    (∀ t > (0 : ℝ), psiCaputoDeriv α 0 ψ A t = -k₁ * A t) ∧
    (∀ t > (0 : ℝ), psiCaputoDeriv β 0 ψ B t = k₁ * A t - k₂ * B t)

lemma isBloodAlcoholSolution_def (α β k₁ k₂ A₀ B₀ : ℝ) (ψ A B : ℝ → ℝ) :
    IsBloodAlcoholSolution α β k₁ k₂ A₀ B₀ ψ A B =
      (A 0 = A₀ ∧ B 0 = B₀ ∧
        (∀ t > (0 : ℝ), psiCaputoDeriv α 0 ψ A t = -k₁ * A t) ∧
        (∀ t > (0 : ℝ), psiCaputoDeriv β 0 ψ B t = k₁ * A t - k₂ * B t)) := by
  rw [IsBloodAlcoholSolution]

@[grind =] theorem isBloodAlcoholSolution_iff {α β k₁ k₂ A₀ B₀ : ℝ} {ψ A B : ℝ → ℝ} :
    IsBloodAlcoholSolution α β k₁ k₂ A₀ B₀ ψ A B ↔
      A 0 = A₀ ∧ B 0 = B₀ ∧
        (∀ t > (0 : ℝ), psiCaputoDeriv α 0 ψ A t = -k₁ * A t) ∧
        (∀ t > (0 : ℝ), psiCaputoDeriv β 0 ψ B t = k₁ * A t - k₂ * B t) := by
  rw [isBloodAlcoholSolution_def]

/-- Compact-interval solution predicate for the $\psi$-Caputo blood alcohol system Eq. (9)
on $[0, b]$. -/
def IsBloodAlcoholSolutionOn (b α β k₁ k₂ A₀ B₀ : ℝ) (ψ A B : ℝ → ℝ) : Prop :=
  A 0 = A₀ ∧ B 0 = B₀ ∧
    (∀ t ∈ Ioo (0 : ℝ) b, psiCaputoDeriv α 0 ψ A t = -k₁ * A t) ∧
    (∀ t ∈ Ioo (0 : ℝ) b, psiCaputoDeriv β 0 ψ B t = k₁ * A t - k₂ * B t)

lemma isBloodAlcoholSolutionOn_def (b α β k₁ k₂ A₀ B₀ : ℝ) (ψ A B : ℝ → ℝ) :
    IsBloodAlcoholSolutionOn b α β k₁ k₂ A₀ B₀ ψ A B =
      (A 0 = A₀ ∧ B 0 = B₀ ∧
        (∀ t ∈ Ioo (0 : ℝ) b, psiCaputoDeriv α 0 ψ A t = -k₁ * A t) ∧
        (∀ t ∈ Ioo (0 : ℝ) b, psiCaputoDeriv β 0 ψ B t = k₁ * A t - k₂ * B t)) := by
  rw [IsBloodAlcoholSolutionOn]

@[grind =] theorem isBloodAlcoholSolutionOn_iff {b α β k₁ k₂ A₀ B₀ : ℝ} {ψ A B : ℝ → ℝ} :
    IsBloodAlcoholSolutionOn b α β k₁ k₂ A₀ B₀ ψ A B ↔
      A 0 = A₀ ∧ B 0 = B₀ ∧
        (∀ t ∈ Ioo (0 : ℝ) b, psiCaputoDeriv α 0 ψ A t = -k₁ * A t) ∧
        (∀ t ∈ Ioo (0 : ℝ) b, psiCaputoDeriv β 0 ψ B t = k₁ * A t - k₂ * B t) := by
  rw [isBloodAlcoholSolutionOn_def]

/-- Analytical stomach alcohol concentration Eq. (10):
$$A(t) = A_0 E_\alpha(-k_1 (\psi(t) - \psi(0))^\alpha).$$ -/
noncomputable def stomachAlcohol (α k₁ A₀ : ℝ) (ψ : ℝ → ℝ) (t : ℝ) : ℝ :=
  A₀ * Real.mittagLefflerOne α (-k₁ * (ψ t - ψ 0) ^ α)

lemma stomachAlcohol_def (α k₁ A₀ : ℝ) (ψ : ℝ → ℝ) (t : ℝ) :
    stomachAlcohol α k₁ A₀ ψ t = A₀ * Real.mittagLefflerOne α (-k₁ * (ψ t - ψ 0) ^ α) := by
  rw [stomachAlcohol]

/-- Initial condition $A(0) = A_0$ for `stomachAlcohol` whenever $\alpha > 0$. -/
@[simp] theorem stomachAlcohol_zero {α : ℝ} (hα : 0 < α) (k₁ A₀ : ℝ) (ψ : ℝ → ℝ) :
    stomachAlcohol α k₁ A₀ ψ 0 = A₀ := by
  rw [stomachAlcohol_def, sub_self, Real.zero_rpow hα.ne', mul_zero,
    Real.mittagLefflerOne_zero, mul_one]

/-- Continuity of `stomachAlcohol` on $[0, \infty)$ for an `IsPsiScaleOnIci 0 ψ` scale. -/
theorem continuousOn_stomachAlcohol {α : ℝ} (hα : 0 < α) (k₁ A₀ : ℝ) {ψ : ℝ → ℝ}
    (hψ : IsPsiScaleOnIci 0 ψ) : ContinuousOn (stomachAlcohol α k₁ A₀ ψ) (Ici 0) := by
  have hml : Continuous (Real.mittagLefflerOne α) :=
    (Real.contDiff_prabhakar hα 1 1).continuous.congr fun x ↦ by
      rw [Real.prabhakar_one_gamma, Real.mittagLefflerOne_def]
  refine continuousOn_const.mul (hml.continuousOn.comp ?_ (mapsTo_univ _ _))
  exact continuousOn_const.mul
    ((hψ.continuousOn.sub continuousOn_const).rpow_const fun _ _ ↦ Or.inr hα.le)

/-- Analytical blood alcohol concentration Eq. (11):
$$B(t) = B_0 E_\beta(-k_2 (\psi(t) - \psi(0))^\beta) +
  k_1 A_0 \sum_{n=0}^\infty \sum_{m=0}^\infty
    \frac{(-k_2)^n (-k_1)^m}{\Gamma((n+1)\beta) \Gamma(\alpha m + 1)}
    \int_0^t (\psi(t) - \psi(\tau))^{\beta + n\beta - 1}
      (\psi(\tau) - \psi(0))^{\alpha m} \psi'(\tau)\,d\tau.$$ -/
noncomputable def bloodAlcohol (α β k₁ k₂ A₀ B₀ : ℝ) (ψ : ℝ → ℝ) (t : ℝ) : ℝ :=
  B₀ * Real.mittagLefflerOne β (-k₂ * (ψ t - ψ 0) ^ β) +
    k₁ * A₀ * ∑' n : ℕ, ∑' m : ℕ,
      ((-k₂) ^ n * (-k₁) ^ m) /
        (Real.Gamma (((n : ℝ) + 1) * β) * Real.Gamma (α * (m : ℝ) + 1)) *
        ∫ τ in Ioo (0 : ℝ) t, (ψ t - ψ τ) ^ (β + (n : ℝ) * β - 1) *
          (ψ τ - ψ 0) ^ (α * (m : ℝ)) * deriv ψ τ

lemma bloodAlcohol_def (α β k₁ k₂ A₀ B₀ : ℝ) (ψ : ℝ → ℝ) (t : ℝ) :
    bloodAlcohol α β k₁ k₂ A₀ B₀ ψ t =
      B₀ * Real.mittagLefflerOne β (-k₂ * (ψ t - ψ 0) ^ β) +
        k₁ * A₀ * ∑' n : ℕ, ∑' m : ℕ,
          ((-k₂) ^ n * (-k₁) ^ m) /
            (Real.Gamma (((n : ℝ) + 1) * β) * Real.Gamma (α * (m : ℝ) + 1)) *
            ∫ τ in Ioo (0 : ℝ) t, (ψ t - ψ τ) ^ (β + (n : ℝ) * β - 1) *
              (ψ τ - ψ 0) ^ (α * (m : ℝ)) * deriv ψ τ := by
  rw [bloodAlcohol]

/-- Closed-form bivariate Mittag-Leffler evaluation of `bloodAlcohol` on any compact interval
$[0, b]$ with `IsIncreasingC1On 0 b ψ`. -/
theorem bloodAlcohol_eq_forcedMittagLefflerKernel_of_isIncreasingC1On
    {α β b t : ℝ} {ψ : ℝ → ℝ} (hα : 0 < α) (hβ : 0 < β) (k₁ k₂ A₀ B₀ : ℝ)
    (hψ : IsIncreasingC1On 0 b ψ) (ht : t ∈ Icc (0 : ℝ) b) :
    bloodAlcohol α β k₁ k₂ A₀ B₀ ψ t =
      B₀ * Real.mittagLefflerOne β (-k₂ * (ψ t - ψ 0) ^ β) +
        k₁ * A₀ * forcedMittagLefflerKernel α β k₁ k₂ (ψ t - ψ 0) := by
  rw [bloodAlcohol_def, doubleSeries_integral_eq_forcedMittagLefflerKernel hα hβ k₁ k₂ hψ ht]

/-- Closed-form bivariate Mittag-Leffler evaluation of `bloodAlcohol` on $[0, \infty)$ for an
`IsPsiScaleOnIci 0 ψ` scale. -/
theorem bloodAlcohol_eq_forcedMittagLefflerKernel
    {α β t : ℝ} {ψ : ℝ → ℝ} (hα : 0 < α) (hβ : 0 < β) (k₁ k₂ A₀ B₀ : ℝ)
    (hψ : IsPsiScaleOnIci 0 ψ) (ht : 0 ≤ t) :
    bloodAlcohol α β k₁ k₂ A₀ B₀ ψ t =
      B₀ * Real.mittagLefflerOne β (-k₂ * (ψ t - ψ 0) ^ β) +
        k₁ * A₀ * forcedMittagLefflerKernel α β k₁ k₂ (ψ t - ψ 0) :=
  bloodAlcohol_eq_forcedMittagLefflerKernel_of_isIncreasingC1On hα hβ k₁ k₂ A₀ B₀
    (hψ.isIncreasingC1On (by linarith : (0 : ℝ) < t + 1)) ⟨ht, by linarith⟩

/-- Initial condition $B(0) = B_0$ for `bloodAlcohol` whenever $\beta > 0$. -/
@[simp] theorem bloodAlcohol_zero {β : ℝ} (hβ : 0 < β) (α k₁ k₂ A₀ B₀ : ℝ) (ψ : ℝ → ℝ) :
    bloodAlcohol α β k₁ k₂ A₀ B₀ ψ 0 = B₀ := by
  rw [bloodAlcohol_def, sub_self, Real.zero_rpow hβ.ne', mul_zero,
    Real.mittagLefflerOne_zero, mul_one]
  simp

/-- Continuity of `bloodAlcohol` on $[0, \infty)$ for an `IsPsiScaleOnIci 0 ψ` scale. -/
theorem continuousOn_bloodAlcohol {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (k₁ k₂ A₀ B₀ : ℝ)
    {ψ : ℝ → ℝ} (hψ : IsPsiScaleOnIci 0 ψ) :
    ContinuousOn (bloodAlcohol α β k₁ k₂ A₀ B₀ ψ) (Ici 0) := by
  have h1 : ContinuousOn (fun t ↦ B₀ * Real.mittagLefflerOne β (-k₂ * (ψ t - ψ 0) ^ β)) (Ici 0) :=
    continuousOn_stomachAlcohol hβ k₂ B₀ hψ
  have h2 : ContinuousOn
      (fun t ↦ k₁ * A₀ * forcedMittagLefflerKernel α β k₁ k₂ (ψ t - ψ 0)) (Ici 0) := by
    refine continuousOn_const.mul ((continuousOn_forcedMittagLefflerKernel hα hβ k₁ k₂).comp
      (hψ.continuousOn.sub continuousOn_const) fun t ht ↦ ?_)
    exact sub_nonneg.mpr (hψ.strictMonoOn.monotoneOn self_mem_Ici ht ht)
  exact (h1.add h2).congr fun t ht ↦
    bloodAlcohol_eq_forcedMittagLefflerKernel hα hβ k₁ k₂ A₀ B₀ hψ ht

/-- **Remark 12 (repaired Eq. (12))**: the double-series
solution Eq. (11) equals the two-parameter Mittag-Leffler $\psi$-convolution
$$B(t) = B_0 E_\beta(-k_2 (\psi(t) - \psi(0))^\beta) +
  k_1 \bigl((\psi(\cdot) - \psi(0))^{\beta - 1}
    E_{\beta, \beta}(-k_2 (\psi(\cdot) - \psi(0))^\beta) *_\psi A\bigr)(t)$$
with $A = \text{stomachAlcohol}\,\alpha\,k_1\,A_0\,\psi$. -/
theorem bloodAlcohol_eq_psiConvolution {α β t : ℝ} {ψ : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (k₁ k₂ A₀ B₀ : ℝ) (hψ : IsPsiScaleOnIci 0 ψ) (ht : 0 ≤ t) :
    bloodAlcohol α β k₁ k₂ A₀ B₀ ψ t =
      B₀ * Real.mittagLefflerOne β (-k₂ * (ψ t - ψ 0) ^ β) +
        k₁ * psiConvolution ψ 0
          (fun τ ↦ (ψ τ - ψ 0) ^ (β - 1) * Real.mittagLeffler β β (-k₂ * (ψ τ - ψ 0) ^ β))
          (stomachAlcohol α k₁ A₀ ψ) t := by
  rw [bloodAlcohol_eq_forcedMittagLefflerKernel hα hβ k₁ k₂ A₀ B₀ hψ ht,
    psiConvolution_comp_sub hψ
      (fun u ↦ u ^ (β - 1) * Real.mittagLeffler β β (-k₂ * u ^ β))
      (stomachAlcohol α k₁ A₀ ψ)]
  have hconv := psiConvolution_mittagLeffler_eq_forcedMittagLefflerKernel hα hβ k₁ k₂
    (hψ.isIncreasingC1On (by linarith : (0 : ℝ) < t + 1)) ⟨ht, by linarith⟩
  rw [← hconv]
  congr 1
  rw [mul_assoc, ← integral_const_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
  rw [stomachAlcohol_def]
  ring

end SystemDefinitions

/-! ### Remarks 9 and 10: Conjugation and Initial-Value Contrast -/

section Remarks

/-- **Remark 9**: conjugation reduction of the $\psi$-Caputo blood alcohol system
Eq. (9) to the classical Caputo system ($\psi = \mathrm{id}$). For any `IsPsiScaleOnIci 0 ψ`
scale and functions $\bar{A} \in C^{\lceil\alpha\rceil}((0, \infty))$,
$\bar{B} \in C^{\lceil\beta\rceil}((0, \infty))$, the pulled-back pair
$(t \mapsto \bar{A}(\psi(t) - \psi(0)), t \mapsto \bar{B}(\psi(t) - \psi(0)))$ solves the
$\psi$-Caputo system Eq. (9) if and only if $(\bar{A}, \bar{B})$ solves the classical Caputo
system Eq. (9) with $\psi = \mathrm{id}$. -/
theorem isBloodAlcoholSolution_comp_iff {α β k₁ k₂ A₀ B₀ : ℝ} {ψ ABar BBar : ℝ → ℝ}
    (hψ : IsPsiScaleOnIci 0 ψ)
    (hA : ContDiffOn ℝ (Nat.ceil α) ABar (Ioi 0))
    (hB : ContDiffOn ℝ (Nat.ceil β) BBar (Ioi 0)) :
    IsBloodAlcoholSolution α β k₁ k₂ A₀ B₀ ψ
        (fun t ↦ ABar (ψ t - ψ 0)) (fun t ↦ BBar (ψ t - ψ 0)) ↔
      IsBloodAlcoholSolution α β k₁ k₂ A₀ B₀ id ABar BBar := by
  have hshift : ∀ (γ : ℝ) (F : ℝ → ℝ), ContDiffOn ℝ (Nat.ceil γ) F (Ioi 0) →
      ∀ t > (0 : ℝ), psiCaputoDeriv γ 0 ψ (fun τ ↦ F (ψ τ - ψ 0)) t =
        psiCaputoDeriv γ 0 id F (ψ t - ψ 0) := fun γ F hF t ht ↦ by
    have hψ_sub : IsIncreasingC1On 0 (t + 1) ψ := hψ.isIncreasingC1On (by linarith)
    let H : ℝ → ℝ := fun w ↦ F (w - ψ 0)
    have hH : ContDiffOn ℝ (Nat.ceil γ) H (Ioo (ψ 0) (ψ (t + 1))) :=
      hF.comp (contDiffOn_id.sub contDiffOn_const) fun w hw ↦ sub_pos.mpr hw.1
    have hconj := psiCaputoDeriv_comp_eq_caputoDeriv (H := H) hψ_sub hH ⟨ht, by linarith⟩
    change psiCaputoDeriv γ 0 ψ (H ∘ ψ) t = _
    rw [hconj]
    -- Shift-invariance of classical Caputo derivative from `ψ 0` to `0`
    have hiter : ∀ k : ℕ, ∀ G : ℝ → ℝ, ∀ w : ℝ,
        iteratedDeriv k (fun x ↦ G (x - ψ 0)) w = iteratedDeriv k G (w - ψ 0) := by
      intro k
      induction k with
      | zero => intro G w; rfl
      | succ k ih =>
        intro G w
        have hd : deriv (fun x ↦ G (x - ψ 0)) = fun x ↦ deriv G (x - ψ 0) := by
          ext x; simpa only [sub_eq_add_neg] using deriv_comp_add_const G (-ψ 0) x
        rw [iteratedDeriv_succ', hd, ih (deriv G) w, iteratedDeriv_succ']
    rw [psiCaputoDeriv_def, psiCaputoDeriv_def]
    split_ifs
    · rw [iteratedPsiDeriv_id, iteratedPsiDeriv_id]; exact hiter (Nat.ceil γ) F (ψ t)
    · rw [psiCaputoDerivOrder_def, psiCaputoDerivOrder_def, psiRiemannLiouvilleIntegral_id,
        psiRiemannLiouvilleIntegral_id, iteratedPsiDeriv_id, iteratedPsiDeriv_id,
        riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
      have hcov := integral_image_eq_integral_abs_deriv_smul (s := Ioo (ψ 0) (ψ t))
        measurableSet_Ioo (f := fun w ↦ w - ψ 0) (f' := fun _ ↦ 1)
        (fun w _ ↦ ((hasDerivAt_id w).sub_const (ψ 0)).hasDerivWithinAt)
        (fun _ _ _ _ h ↦ sub_left_inj.mp h)
        (fun v ↦ ((ψ t - ψ 0 - v) ^ (((Nat.ceil γ : ℝ) - γ) - 1) /
          Real.Gamma ((Nat.ceil γ : ℝ) - γ)) • iteratedDeriv (Nat.ceil γ) F v)
      have himg : (fun w ↦ w - ψ 0) '' Ioo (ψ 0) (ψ t) = Ioo 0 (ψ t - ψ 0) := by
        ext v; constructor
        · rintro ⟨w, hw, rfl⟩; exact ⟨sub_pos.mpr hw.1, sub_lt_sub_right hw.2 (ψ 0)⟩
        · intro hv
          exact ⟨v + ψ 0, ⟨by linarith [hv.1], by linarith [hv.2]⟩, add_sub_cancel_right v (ψ 0)⟩
      rw [himg] at hcov
      rw [hcov]
      refine setIntegral_congr_fun measurableSet_Ioo fun w _ ↦ ?_
      rw [abs_one, one_smul, hiter (Nat.ceil γ) F w,
        show ψ t - ψ 0 - (w - ψ 0) = ψ t - w by ring]
  simp only [isBloodAlcoholSolution_iff, sub_self]
  constructor
  · rintro ⟨hA0, hB0, hAeq, hBeq⟩
    refine ⟨hA0, hB0, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · let t := psiShiftInv 0 ψ u
      have ht : 0 < t := hψ.mapsTo_psiShiftInv_Ioi hu
      have hψt : ψ t - ψ 0 = u := by
        dsimp only [t]; rw [hψ.apply_psiShiftInv (mem_Ioi.mp hu).le, add_sub_cancel_right]
      have h := hAeq t ht
      rw [hshift α ABar hA t ht, hψt] at h
      exact h
    · let t := psiShiftInv 0 ψ u
      have ht : 0 < t := hψ.mapsTo_psiShiftInv_Ioi hu
      have hψt : ψ t - ψ 0 = u := by
        dsimp only [t]; rw [hψ.apply_psiShiftInv (mem_Ioi.mp hu).le, add_sub_cancel_right]
      have h := hBeq t ht
      rw [hshift β BBar hB t ht, hψt] at h
      exact h
  · rintro ⟨hA0, hB0, hAeq, hBeq⟩
    refine ⟨hA0, hB0, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have hu : 0 < ψ t - ψ 0 := sub_pos.mpr (hψ.strictMonoOn self_mem_Ici ht.le ht)
      rw [hshift α ABar hA t ht]
      exact hAeq (ψ t - ψ 0) hu
    · have hu : 0 < ψ t - ψ 0 := sub_pos.mpr (hψ.strictMonoOn self_mem_Ici ht.le ht)
      rw [hshift β BBar hB t ht]
      exact hBeq (ψ t - ψ 0) hu

/-- **Remark 10**: contrast between the $\psi$-Caputo and
$\psi$-Riemann–Liouville fractional derivatives on constant functions. For $\alpha \in (0, 1)$,
`IsIncreasingC1On a b ψ`, $t \in (a, b)$, and $c \in \mathbb{R}$,
$${}^C D_{a^+}^{\alpha, \psi} c = 0, \qquad
  {}^{RL} D_{a^+}^{\alpha, \psi} c = \frac{c (\psi(t) - \psi(a))^{-\alpha}}{\Gamma(1 - \alpha)},$$
so the $\psi$-Caputo operator annihilates constants and admits standard pointwise initial
conditions $A(0) = A_0$, $B(0) = B_0$. -/
theorem psiCaputoDeriv_and_psiRiemannLiouvilleDeriv_const {α a b t : ℝ} {ψ : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hψ : IsIncreasingC1On a b ψ) (ht : t ∈ Ioo a b) (c : ℝ) :
    psiCaputoDeriv α a ψ (fun _ ↦ c) t = 0 ∧
      psiRiemannLiouvilleDeriv α a ψ (fun _ ↦ c) t =
        c * (ψ t - ψ a) ^ (-α) / Real.Gamma (1 - α) := by
  refine ⟨psiCaputoDeriv_const hα0 a ψ c t, ?_⟩
  have hfl : Nat.floor α = 0 := Nat.floor_eq_zero.mpr hα1
  rw [psiRiemannLiouvilleDeriv_def, hfl, zero_add, psiRiemannLiouvilleDerivOrder_def,
    Nat.cast_one, iteratedPsiDeriv_one, psiDeriv_def]
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hrl_eq : EqOn (psiRiemannLiouvilleIntegral ψ (1 - α) a (fun _ ↦ c))
      (fun τ ↦ (1 / Real.Gamma (2 - α)) * ((ψ τ - ψ a) ^ (1 - α) * c)) (Ioo a b) := by
    intro τ hτ
    have h := psiRiemannLiouvilleIntegral_sub_rpow_of_nonneg (α := 1 - α) (γ := 0) h1α le_rfl hψ
      (Ioo_subset_Icc_self hτ) c
    simp only [Real.rpow_zero, one_mul, add_zero, zero_add, Real.Gamma_one, smul_eq_mul] at h
    rw [show 1 - α + 1 = 2 - α by ring, mul_assoc] at h
    exact h
  have hda_ψ : HasDerivAt ψ (deriv ψ t) t := by
    have hdw := ((hψ.contDiffOn.differentiableOn one_ne_zero) t
      (Ioo_subset_Icc_self ht)).hasDerivWithinAt
    rw [hψ.deriv_eq_derivWithin ht]
    exact hdw.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hpos : 0 < ψ t - ψ a :=
    sub_pos.mpr (hψ.strictMonoOn ⟨le_rfl, (ht.1.trans ht.2).le⟩ (Ioo_subset_Icc_self ht) ht.1)
  have hda_pow : HasDerivAt (fun τ ↦ (ψ τ - ψ a) ^ (1 - α))
      ((1 - α) * (ψ t - ψ a) ^ (-α) * deriv ψ t) t := by
    have hsub : HasDerivAt (fun τ ↦ ψ τ - ψ a) (deriv ψ t) t := hda_ψ.sub_const (ψ a)
    have hr := hsub.rpow_const (p := 1 - α) (Or.inl hpos.ne')
    convert hr using 1
    rw [show (1 - α) - 1 = -α by ring]
    ring
  have hda_rhs : HasDerivAt
      (fun τ ↦ (1 / Real.Gamma (2 - α)) * ((ψ τ - ψ a) ^ (1 - α) * c))
      ((1 / Real.Gamma (2 - α)) * (((1 - α) * (ψ t - ψ a) ^ (-α) * deriv ψ t) * c)) t :=
    (hda_pow.mul_const c).const_mul (1 / Real.Gamma (2 - α))
  rw [(hrl_eq.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)).deriv_eq, hda_rhs.deriv, smul_eq_mul]
  have hG1 : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos h1α).ne'
  have hG2 : Real.Gamma (2 - α) = (1 - α) * Real.Gamma (1 - α) := by
    rw [show 2 - α = (1 - α) + 1 by ring, Real.Gamma_add_one h1α.ne']
  have hψ' : deriv ψ t ≠ 0 := (hψ.deriv_pos ht).ne'
  rw [hG2]
  field_simp [hG1, h1α.ne', hψ']

end Remarks

/-! ### Theorem 11: Existence and Laplace-Transform Uniqueness -/

section MainTheorem

/-- **Theorem 11, compact-interval existence**: for **all** $\alpha, \beta > 0$,
any $b > 0$, any `IsIncreasingC1On 0 b ψ`, and any parameters $k_1, k_2, A_0, B_0 \in \mathbb{R}$,
the formulas Eq. (10) (`stomachAlcohol`) and Eq. (11) (`bloodAlcohol`) solve the
$\psi$-Caputo blood alcohol system Eq. (9) on $[0, b]$. -/
theorem theorem_new_existence_on {α β b : ℝ} {ψ : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (k₁ k₂ A₀ B₀ : ℝ) (hψ : IsIncreasingC1On 0 b ψ) :
    IsBloodAlcoholSolutionOn b α β k₁ k₂ A₀ B₀ ψ
      (stomachAlcohol α k₁ A₀ ψ) (bloodAlcohol α β k₁ k₂ A₀ B₀ ψ) := by
  refine ⟨stomachAlcohol_zero hα k₁ A₀ ψ, bloodAlcohol_zero hβ α k₁ k₂ A₀ B₀ ψ, ?_, ?_⟩
  · intro t ht
    have hsmul : stomachAlcohol α k₁ A₀ ψ =
        A₀ • (fun τ ↦ Real.mittagLefflerOne α (-k₁ * (ψ τ - ψ 0) ^ α)) := by
      ext τ; simp [stomachAlcohol_def]
    rw [hsmul, psiCaputoDeriv_const_smul,
      psiCaputoDeriv_mittagLefflerOne_sub_rpow hα (-k₁) hψ ht]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · intro t ht
    have hcongr : EqOn (bloodAlcohol α β k₁ k₂ A₀ B₀ ψ)
        (fun τ ↦ B₀ * Real.mittagLefflerOne β (-k₂ * (ψ τ - ψ 0) ^ β) +
          (k₁ * A₀) * forcedMittagLefflerKernel α β k₁ k₂ (ψ τ - ψ 0)) (Ioo 0 b) :=
      fun τ hτ ↦ bloodAlcohol_eq_forcedMittagLefflerKernel_of_isIncreasingC1On
        hα hβ k₁ k₂ A₀ B₀ hψ (Ioo_subset_Icc_self hτ)
    rw [psiCaputoDeriv_congr hcongr ht,
      psiCaputoDeriv_linComb_mittagLeffler_forced hα hβ k₁ k₂ B₀ (k₁ * A₀) hψ ht,
      bloodAlcohol_eq_forcedMittagLefflerKernel_of_isIncreasingC1On
        hα hβ k₁ k₂ A₀ B₀ hψ (Ioo_subset_Icc_self ht),
      stomachAlcohol_def]
    ring

/-- **Theorem 11, global existence**: for **all** $\alpha, \beta > 0$,
any `IsPsiScaleOnIci 0 ψ`, and any parameters $k_1, k_2, A_0, B_0 \in \mathbb{R}$, the formulas
Eq. (10) (`stomachAlcohol`) and Eq. (11) (`bloodAlcohol`) solve the $\psi$-Caputo
blood alcohol system Eq. (9) on $[0, \infty)$. -/
theorem theorem_new_existence {α β : ℝ} {ψ : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (k₁ k₂ A₀ B₀ : ℝ) (hψ : IsPsiScaleOnIci 0 ψ) :
    IsBloodAlcoholSolution α β k₁ k₂ A₀ B₀ ψ
      (stomachAlcohol α k₁ A₀ ψ) (bloodAlcohol α β k₁ k₂ A₀ B₀ ψ) := by
  refine ⟨stomachAlcohol_zero hα k₁ A₀ ψ, bloodAlcohol_zero hβ α k₁ k₂ A₀ B₀ ψ, ?_, ?_⟩
  · intro t ht
    exact (theorem_new_existence_on hα hβ k₁ k₂ A₀ B₀
      (hψ.isIncreasingC1On (by linarith : (0 : ℝ) < t + 1))).2.2.1 t ⟨ht, by linarith⟩
  · intro t ht
    exact (theorem_new_existence_on hα hβ k₁ k₂ A₀ B₀
      (hψ.isIncreasingC1On (by linarith : (0 : ℝ) < t + 1))).2.2.2 t ⟨ht, by linarith⟩

/-- Generalized $\psi$-Laplace transform of `stomachAlcohol`: for $\alpha, s > 0$ with
$|k_1| < s^\alpha$,
$$\mathcal{L}_{\psi, 0}\{A\}(s) = A_0 \frac{s^{\alpha - 1}}{s^\alpha + k_1}.$$ -/
theorem realPsiLaplaceTransform_stomachAlcohol {α k₁ A₀ s : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsPsiScaleOnIci 0 ψ) (hα : 0 < α) (hs : 0 < s) (hk₁ : |k₁| < s ^ α) :
    PsiLaplaceIntegrable ψ 0 (stomachAlcohol α k₁ A₀ ψ) s ∧
      realPsiLaplaceTransform ψ 0 (stomachAlcohol α k₁ A₀ ψ) s =
        A₀ * (s ^ (α - 1) / (s ^ α + k₁)) := by
  have hk₁' : |-k₁| < s ^ α := by simpa only [abs_neg] using hk₁
  have hint0 := psiLaplaceIntegrable_mittagLefflerOne (lam := -k₁) hψ hα hs hk₁'
  have hlap0 := realPsiLaplaceTransform_mittagLefflerOne (lam := -k₁) hψ hα hs hk₁'
  refine ⟨?_, ?_⟩
  · rw [psiLaplaceIntegrable_iff] at hint0 ⊢
    exact IntegrableOn.congr_fun (hint0.const_mul A₀)
      (fun t _ ↦ by rw [stomachAlcohol_def]; ring) measurableSet_Ioi
  · have hrew : stomachAlcohol α k₁ A₀ ψ =
        fun t ↦ A₀ * Real.mittagLefflerOne α (-k₁ * (ψ t - ψ 0) ^ α) := by
      ext t; exact stomachAlcohol_def α k₁ A₀ ψ t
    rw [hrew, realPsiLaplaceTransform_const_mul, hlap0, sub_neg_eq_add]

/-- Generalized $\psi$-Laplace transform of `bloodAlcohol`: for $\alpha, \beta, s > 0$ with
$|k_1| < s^\alpha$ and $|k_2| < s^\beta$,
$$\mathcal{L}_{\psi, 0}\{B\}(s) = B_0 \frac{s^{\beta - 1}}{s^\beta + k_2} +
  \frac{k_1 A_0 s^{\alpha - 1}}{(s^\alpha + k_1)(s^\beta + k_2)}.$$ -/
theorem realPsiLaplaceTransform_bloodAlcohol {α β k₁ k₂ A₀ B₀ s : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsPsiScaleOnIci 0 ψ) (hα : 0 < α) (hβ : 0 < β) (hs : 0 < s)
    (hk₁ : |k₁| < s ^ α) (hk₂ : |k₂| < s ^ β) :
    PsiLaplaceIntegrable ψ 0 (bloodAlcohol α β k₁ k₂ A₀ B₀ ψ) s ∧
      realPsiLaplaceTransform ψ 0 (bloodAlcohol α β k₁ k₂ A₀ B₀ ψ) s =
        B₀ * (s ^ (β - 1) / (s ^ β + k₂)) +
          k₁ * (A₀ * (s ^ (α - 1) / (s ^ α + k₁))) / (s ^ β + k₂) := by
  have hk₁' : |-k₁| < s ^ α := by simpa only [abs_neg] using hk₁
  have hk₂' : |-k₂| < s ^ β := by simpa only [abs_neg] using hk₂
  let K : ℝ → ℝ := fun τ ↦ (ψ τ - ψ 0) ^ (β - 1) * Real.mittagLeffler β β (-k₂ * (ψ τ - ψ 0) ^ β)
  let A := stomachAlcohol α k₁ A₀ ψ
  have hK_int : PsiLaplaceIntegrable ψ 0 K s :=
    psiLaplaceIntegrable_rpow_mul_mittagLeffler (lam := -k₂) hψ hβ hβ hs hk₂'
  have hK_lap : realPsiLaplaceTransform ψ 0 K s = 1 / (s ^ β + k₂) := by
    have h := realPsiLaplaceTransform_rpow_mul_mittagLeffler (lam := -k₂) hψ hβ hβ hs hk₂'
    simpa only [sub_self, Real.rpow_zero, sub_neg_eq_add] using h
  have hA := realPsiLaplaceTransform_stomachAlcohol (A₀ := A₀) hψ hα hs hk₁
  have hK_meas : AEStronglyMeasurable (K ∘ psiShiftInv 0 ψ) (volume.restrict (Ioi 0)) := by
    have hcont : ContinuousOn (K ∘ psiShiftInv 0 ψ) (Ioi 0) := by
      refine (Real.continuousOn_prabhakarKernel_Ioi hβ β (-k₂) 1).congr fun u hu ↦ ?_
      dsimp only [K, Function.comp_apply]
      rw [hψ.apply_psiShiftInv (mem_Ioi.mp hu).le, add_sub_cancel_right,
        Real.prabhakarKernel_def, Real.prabhakar_one_gamma]
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hA_meas : AEStronglyMeasurable (A ∘ psiShiftInv 0 ψ) (volume.restrict (Ioi 0)) :=
    ((continuousOn_stomachAlcohol hα k₁ A₀ hψ).comp hψ.continuousOn_psiShiftInv
      hψ.mapsTo_psiShiftInv |>.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  obtain ⟨hconv_int, hconv_lap⟩ :=
    realPsiLaplaceTransform_psiConvolution hψ hK_meas hA_meas hK_int hA.1
  have hhom := realPsiLaplaceTransform_stomachAlcohol (A₀ := B₀) hψ hβ hs hk₂
  have hcongr_Ioi : EqOn (bloodAlcohol α β k₁ k₂ A₀ B₀ ψ)
      (fun t ↦ stomachAlcohol β k₂ B₀ ψ t + k₁ * psiConvolution ψ 0 K A t) (Ioi 0) :=
    fun t ht ↦ by
      dsimp only
      rw [bloodAlcohol_eq_psiConvolution hα hβ k₁ k₂ A₀ B₀ hψ (mem_Ioi.mp ht).le,
        stomachAlcohol_def]
  have hterm2_int : PsiLaplaceIntegrable ψ 0 (fun t ↦ k₁ * psiConvolution ψ 0 K A t) s := by
    rw [psiLaplaceIntegrable_iff] at hconv_int ⊢
    exact IntegrableOn.congr_fun (hconv_int.const_mul k₁) (fun t _ ↦ by ring) measurableSet_Ioi
  have hsum_int : PsiLaplaceIntegrable ψ 0
      (fun t ↦ stomachAlcohol β k₂ B₀ ψ t + k₁ * psiConvolution ψ 0 K A t) s := by
    have h1 := psiLaplaceIntegrable_iff.mp hhom.1
    have h2 := psiLaplaceIntegrable_iff.mp hterm2_int
    rw [psiLaplaceIntegrable_iff]
    exact IntegrableOn.congr_fun (h1.add h2) (fun t _ ↦ by simp only [Pi.add_apply]; ring)
      measurableSet_Ioi
  refine ⟨?_, ?_⟩
  · rw [psiLaplaceIntegrable_iff] at hsum_int ⊢
    exact IntegrableOn.congr_fun hsum_int (fun t ht ↦ by rw [hcongr_Ioi ht]) measurableSet_Ioi
  · rw [realPsiLaplaceTransform_congr hcongr_Ioi s,
      realPsiLaplaceTransform_add hhom.1 hterm2_int,
      realPsiLaplaceTransform_const_mul, hhom.2, hconv_lap, hK_lap, hA.2]
    ring

/-- **Theorem 11, Lerch uniqueness via the generalized $\psi$-Laplace
transform** (faithful to the proof in L399–453): if $(A, B)$ solves the $\psi$-Caputo blood
alcohol system Eq. (9) for $\alpha, \beta > 0$, satisfies the regularity and $\psi$-Laplace
integrability hypotheses of Lemma 7 for all $s \ge s_0$ (with $A_\psi^{[k]}$,
$B_\psi^{[k]}$ continuous on $[0, \infty)$ and $C^1$ on $(0, \infty)$ for $k < \lceil\alpha\rceil$,
resp. $k < \lceil\beta\rceil$), and has vanishing higher-order initial $\psi$-derivatives
$A_\psi^{[k]}(0) = 0$ ($1 \le k < \lceil\alpha\rceil$) and $B_\psi^{[k]}(0) = 0$
($1 \le k < \lceil\beta\rceil$), then $A$ and $B$ agree on $[0, \infty)$ with `stomachAlcohol`
Eq. (10) and `bloodAlcohol` Eq. (11). -/
theorem theorem_new_uniqueness {α β k₁ k₂ A₀ B₀ s₀ : ℝ} {ψ A B : ℝ → ℝ}
    (hψ : IsPsiScaleOnIci 0 ψ) (hα : 0 < α) (hβ : 0 < β)
    (hsol : IsBloodAlcoholSolution α β k₁ k₂ A₀ B₀ ψ A B)
    (hA_cont : ∀ k < Nat.ceil α, ContinuousOn (iteratedPsiDeriv k ψ A) (Ici 0))
    (hB_cont : ∀ k < Nat.ceil β, ContinuousOn (iteratedPsiDeriv k ψ B) (Ici 0))
    (hA_cd : ∀ k < Nat.ceil α, ContDiffOn ℝ 1 (iteratedPsiDeriv k ψ A) (Ioi 0))
    (hB_cd : ∀ k < Nat.ceil β, ContDiffOn ℝ 1 (iteratedPsiDeriv k ψ B) (Ioi 0))
    (hA_int : ∀ s ≥ s₀, PsiLaplaceIntegrable ψ 0 (iteratedPsiDeriv (Nat.ceil α) ψ A) s)
    (hB_int : ∀ s ≥ s₀, PsiLaplaceIntegrable ψ 0 (iteratedPsiDeriv (Nat.ceil β) ψ B) s)
    (hA_init : ∀ k, 1 ≤ k → k < Nat.ceil α → iteratedPsiDeriv k ψ A 0 = 0)
    (hB_init : ∀ k, 1 ≤ k → k < Nat.ceil β → iteratedPsiDeriv k ψ B 0 = 0) :
    EqOn A (stomachAlcohol α k₁ A₀ ψ) (Ici 0) ∧
      EqOn B (bloodAlcohol α β k₁ k₂ A₀ B₀ ψ) (Ici 0) := by
  obtain ⟨hA0, hB0, hAeq, hBeq⟩ := isBloodAlcoholSolution_iff.mp hsol
  have hA0_cont : ContinuousOn A (Ici 0) := by
    simpa only [iteratedPsiDeriv_zero] using hA_cont 0 (Nat.ceil_pos.mpr hα)
  have hB0_cont : ContinuousOn B (Ici 0) := by
    simpa only [iteratedPsiDeriv_zero] using hB_cont 0 (Nat.ceil_pos.mpr hβ)
  -- Choose threshold `s₁` strictly above `s₀`, `0`, `|k₁|^(1/α)`, and `|k₂|^(1/β)`
  let s₁ : ℝ := max (max s₀ 1) (max ((|k₁| + 1) ^ (1 / α)) ((|k₂| + 1) ^ (1 / β)))
  have hs₁_ge : s₀ ≤ s₁ := (le_max_left s₀ 1).trans (le_max_left _ _)
  have hs₁_pos : 0 < s₁ := lt_of_lt_of_le zero_lt_one ((le_max_right s₀ 1).trans (le_max_left _ _))
  have hk₁_lt : ∀ s ≥ s₁, |k₁| < s ^ α := fun s hs ↦ by
    have hbase : (|k₁| + 1) ^ (1 / α) ≤ s :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hs
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hbase hα.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one] at hpow
    linarith
  have hk₂_lt : ∀ s ≥ s₁, |k₂| < s ^ β := fun s hs ↦ by
    have hbase : (|k₂| + 1) ^ (1 / β) ≤ s :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hs
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hbase hβ.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ.ne', Real.rpow_one] at hpow
    linarith
  -- Step 1: Laplace transform of the first equation gives `L_ψ{A}(s) = A₀ s^(α-1) / (s^α + k₁)`
  have hA_lap_int : ∀ s ≥ s₁, PsiLaplaceIntegrable ψ 0 A s := fun s hs ↦
    (realPsiLaplaceTransform_iteratedPsiDeriv hψ (lt_of_lt_of_le hs₁_pos hs) (Nat.ceil α)
      hA_cont hA_cd (hA_int s (hs₁_ge.trans hs))).1
  have hA_lap_eq : ∀ s ≥ s₁,
      realPsiLaplaceTransform ψ 0 A s =
        realPsiLaplaceTransform ψ 0 (stomachAlcohol α k₁ A₀ ψ) s := fun s hs ↦ by
    have hs_pos : 0 < s := lt_of_lt_of_le hs₁_pos hs
    have hflt := realPsiLaplaceTransform_psiCaputoDeriv hψ hs_pos hA_cont hA_cd
      (hA_int s (hs₁_ge.trans hs))
    have hsumA : ∑ k ∈ Finset.range (Nat.ceil α), s ^ (-(k : ℝ) - 1) * iteratedPsiDeriv k ψ A 0 =
        s ^ (-1 : ℝ) * A₀ := by
      rw [Finset.sum_eq_single 0]
      · simp [iteratedPsiDeriv_zero, hA0]
      · intro k hk hne
        rw [hA_init k (Nat.one_le_iff_ne_zero.mpr hne) (Finset.mem_range.mp hk), mul_zero]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.ceil_pos.mpr hα)) h0
    rw [hsumA] at hflt
    have hcongrA : EqOn (psiCaputoDeriv α 0 ψ A) (fun t ↦ -k₁ * A t) (Ioi 0) :=
      fun t ht ↦ hAeq t ht
    rw [realPsiLaplaceTransform_congr hcongrA s, realPsiLaplaceTransform_const_mul] at hflt
    have hden : s ^ α + k₁ ≠ 0 := by
      have := lt_of_le_of_lt (neg_le_abs k₁) (hk₁_lt s hs)
      linarith
    have hrp : s ^ α * s ^ (-1 : ℝ) = s ^ (α - 1) := by
      rw [← Real.rpow_add hs_pos]; ring_nf
    rw [mul_sub, ← mul_assoc, hrp] at hflt
    have halg : (s ^ α + k₁) * realPsiLaplaceTransform ψ 0 A s = A₀ * s ^ (α - 1) := by
      linarith
    rw [(realPsiLaplaceTransform_stomachAlcohol hψ hα hs_pos (hk₁_lt s hs)).2]
    field_simp [hden]
    linarith
  have hA_eq : EqOn A (stomachAlcohol α k₁ A₀ ψ) (Ici 0) :=
    eqOn_of_realPsiLaplaceTransform_eq hψ hA0_cont (continuousOn_stomachAlcohol hα k₁ A₀ hψ)
      (hA_lap_int s₁ le_rfl)
      (realPsiLaplaceTransform_stomachAlcohol hψ hα hs₁_pos (hk₁_lt s₁ le_rfl)).1
      hA_lap_eq
  -- Step 2: Laplace transform of the second equation gives `L_ψ{B}(s) = L_ψ{bloodAlcohol}(s)`
  have hB_lap_int : ∀ s ≥ s₁, PsiLaplaceIntegrable ψ 0 B s := fun s hs ↦
    (realPsiLaplaceTransform_iteratedPsiDeriv hψ (lt_of_lt_of_le hs₁_pos hs) (Nat.ceil β)
      hB_cont hB_cd (hB_int s (hs₁_ge.trans hs))).1
  have hB_lap_eq : ∀ s ≥ s₁,
      realPsiLaplaceTransform ψ 0 B s =
        realPsiLaplaceTransform ψ 0 (bloodAlcohol α β k₁ k₂ A₀ B₀ ψ) s := fun s hs ↦ by
    have hs_pos : 0 < s := lt_of_lt_of_le hs₁_pos hs
    have hflt := realPsiLaplaceTransform_psiCaputoDeriv hψ hs_pos hB_cont hB_cd
      (hB_int s (hs₁_ge.trans hs))
    have hsumB : ∑ k ∈ Finset.range (Nat.ceil β), s ^ (-(k : ℝ) - 1) * iteratedPsiDeriv k ψ B 0 =
        s ^ (-1 : ℝ) * B₀ := by
      rw [Finset.sum_eq_single 0]
      · simp [iteratedPsiDeriv_zero, hB0]
      · intro k hk hne
        rw [hB_init k (Nat.one_le_iff_ne_zero.mpr hne) (Finset.mem_range.mp hk), mul_zero]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.ceil_pos.mpr hβ)) h0
    rw [hsumB] at hflt
    have hcongrB : EqOn (psiCaputoDeriv β 0 ψ B) (fun t ↦ k₁ * A t - k₂ * B t) (Ioi 0) :=
      fun t ht ↦ hBeq t ht
    have hA_int_s : PsiLaplaceIntegrable ψ 0 (fun t ↦ k₁ * A t) s := by
      have hi := psiLaplaceIntegrable_iff.mp (hA_lap_int s hs)
      rw [psiLaplaceIntegrable_iff]
      exact IntegrableOn.congr_fun (hi.const_mul k₁) (fun t _ ↦ by ring) measurableSet_Ioi
    have hB_int_s : PsiLaplaceIntegrable ψ 0 (fun t ↦ k₂ * B t) s := by
      have hi := psiLaplaceIntegrable_iff.mp (hB_lap_int s hs)
      rw [psiLaplaceIntegrable_iff]
      exact IntegrableOn.congr_fun (hi.const_mul k₂) (fun t _ ↦ by ring) measurableSet_Ioi
    rw [realPsiLaplaceTransform_congr hcongrB s,
      realPsiLaplaceTransform_sub hA_int_s hB_int_s,
      realPsiLaplaceTransform_const_mul, realPsiLaplaceTransform_const_mul,
      hA_lap_eq s hs,
      (realPsiLaplaceTransform_stomachAlcohol hψ hα hs_pos (hk₁_lt s hs)).2] at hflt
    have hden : s ^ β + k₂ ≠ 0 := by
      have := lt_of_le_of_lt (neg_le_abs k₂) (hk₂_lt s hs)
      linarith
    have hrp : s ^ β * s ^ (-1 : ℝ) = s ^ (β - 1) := by
      rw [← Real.rpow_add hs_pos]; ring_nf
    rw [mul_sub, ← mul_assoc (s ^ β), hrp] at hflt
    have halg : (s ^ β + k₂) * realPsiLaplaceTransform ψ 0 B s =
        B₀ * s ^ (β - 1) + k₁ * (A₀ * (s ^ (α - 1) / (s ^ α + k₁))) := by
      linarith
    rw [(realPsiLaplaceTransform_bloodAlcohol hψ hα hβ hs_pos (hk₁_lt s hs) (hk₂_lt s hs)).2]
    have htarget : realPsiLaplaceTransform ψ 0 B s =
        (B₀ * s ^ (β - 1) + k₁ * (A₀ * (s ^ (α - 1) / (s ^ α + k₁)))) / (s ^ β + k₂) :=
      eq_div_of_mul_eq hden (by rw [mul_comm]; exact halg)
    rw [htarget]
    ring
  have hB_eq : EqOn B (bloodAlcohol α β k₁ k₂ A₀ B₀ ψ) (Ici 0) :=
    eqOn_of_realPsiLaplaceTransform_eq hψ hB0_cont (continuousOn_bloodAlcohol hα hβ k₁ k₂ A₀ B₀ hψ)
      (hB_lap_int s₁ le_rfl)
      (realPsiLaplaceTransform_bloodAlcohol hψ hα hβ hs₁_pos
        (hk₁_lt s₁ le_rfl) (hk₂_lt s₁ le_rfl)).1
      hB_lap_eq
  exact ⟨hA_eq, hB_eq⟩

/-- **Theorem 11, Lerch uniqueness for fractional orders $\alpha, \beta \in
(0, 1]$**: when $\alpha, \beta \le 1$, we have $\lceil\alpha\rceil = \lceil\beta\rceil = 1$, so
any solution $(A, B)$ continuous on $[0, \infty)$ and $C^1$ on $(0, \infty)$ whose first
$\psi$-derivatives are $\psi$-Laplace integrable for $s \ge s_0$ is uniquely determined by
$A(0) = A_0$ and $B(0) = B_0$, with no additional higher-order initial conditions. -/
theorem theorem_new_uniqueness_le_one {α β k₁ k₂ A₀ B₀ s₀ : ℝ} {ψ A B : ℝ → ℝ}
    (hψ : IsPsiScaleOnIci 0 ψ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hsol : IsBloodAlcoholSolution α β k₁ k₂ A₀ B₀ ψ A B)
    (hA_cont : ContinuousOn A (Ici 0)) (hB_cont : ContinuousOn B (Ici 0))
    (hA_cd : ContDiffOn ℝ 1 A (Ioi 0)) (hB_cd : ContDiffOn ℝ 1 B (Ioi 0))
    (hA_int : ∀ s ≥ s₀, PsiLaplaceIntegrable ψ 0 (psiDeriv ψ A) s)
    (hB_int : ∀ s ≥ s₀, PsiLaplaceIntegrable ψ 0 (psiDeriv ψ B) s) :
    EqOn A (stomachAlcohol α k₁ A₀ ψ) (Ici 0) ∧
      EqOn B (bloodAlcohol α β k₁ k₂ A₀ B₀ ψ) (Ici 0) := by
  have hca : Nat.ceil α = 1 :=
    le_antisymm (Nat.ceil_le.mpr (by exact_mod_cast hα1)) (Nat.ceil_pos.mpr hα0)
  have hcb : Nat.ceil β = 1 :=
    le_antisymm (Nat.ceil_le.mpr (by exact_mod_cast hβ1)) (Nat.ceil_pos.mpr hβ0)
  refine theorem_new_uniqueness (s₀ := s₀) hψ hα0 hβ0 hsol
    (fun k hk ↦ ?_) (fun k hk ↦ ?_) (fun k hk ↦ ?_) (fun k hk ↦ ?_)
    (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    (fun k hk1 hk2 ↦ by omega) (fun k hk1 hk2 ↦ by omega)
  · have hk0 : k = 0 := by omega
    subst hk0; simpa only [iteratedPsiDeriv_zero] using hA_cont
  · have hk0 : k = 0 := by omega
    subst hk0; simpa only [iteratedPsiDeriv_zero] using hB_cont
  · have hk0 : k = 0 := by omega
    subst hk0; simpa only [iteratedPsiDeriv_zero] using hA_cd
  · have hk0 : k = 0 := by omega
    subst hk0; simpa only [iteratedPsiDeriv_zero] using hB_cd
  · simpa only [hca, iteratedPsiDeriv_one] using hA_int s hs
  · simpa only [hcb, iteratedPsiDeriv_one] using hB_int s hs

/-- **Theorem 11, complex $\psi$-Laplace transform for $AC_\psi^n$ solutions**
(`Wanassi_Torres-accepted.tex:400-438`, using complex Lemma 7 `psiLaplaceTransform_psiCaputoDeriv`):
for any solution $(A, B)$ of Eq. (9) with $A \in AC_\psi^{\lceil\alpha\rceil}[0, b]$,
$B \in AC_\psi^{\lceil\beta\rceil}[0, b]$ ($\forall b > 0$), $\psi$-exponential order $c$ on all
iterated $\psi$-derivatives, and vanishing higher initial $\psi$-derivatives, its complex
$\psi$-Laplace transforms at any $s \in \mathbb{C}$ with $\mathrm{Re}(s) > \max(c, 0)$,
$s^\alpha + k_1 \neq 0$, and $s^\beta + k_2 \neq 0$ match the closed-form rational transforms. -/
theorem theorem_new_psiLaplaceTransform_of_isPsiAbsContOn {α β k₁ k₂ A₀ B₀ c : ℝ}
    {ψ A B : ℝ → ℝ} {s : ℂ}
    (hψ : IsPsiScaleOnIci 0 ψ) (hα : 0 < α) (hβ : 0 < β)
    (hsol : IsBloodAlcoholSolution α β k₁ k₂ A₀ B₀ ψ A B)
    (hA_ac : ∀ b > (0 : ℝ), IsPsiAbsContOn (Nat.ceil α) ψ A 0 b)
    (hB_ac : ∀ b > (0 : ℝ), IsPsiAbsContOn (Nat.ceil β) ψ B 0 b)
    (hA_exp : ∀ k ≤ Nat.ceil α, IsPsiExpOrder ψ c (iteratedPsiDeriv k ψ A))
    (hB_exp : ∀ k ≤ Nat.ceil β, IsPsiExpOrder ψ c (iteratedPsiDeriv k ψ B))
    (hA_init : ∀ k, 1 ≤ k → k < Nat.ceil α → iteratedPsiDeriv k ψ A 0 = 0)
    (hB_init : ∀ k, 1 ≤ k → k < Nat.ceil β → iteratedPsiDeriv k ψ B 0 = 0)
    (hs : max c 0 < s.re)
    (hdenA : s ^ (α : ℂ) + (k₁ : ℂ) ≠ 0) (hdenB : s ^ (β : ℂ) + (k₂ : ℂ) ≠ 0) :
    PsiLaplaceIntegrableComplex ψ 0 (fun t ↦ (A t : ℂ)) s ∧
      PsiLaplaceIntegrableComplex ψ 0 (fun t ↦ (B t : ℂ)) s ∧
      psiLaplaceTransform ψ 0 (fun t ↦ (A t : ℂ)) s =
        (A₀ : ℂ) * (s ^ ((α : ℂ) - 1) / (s ^ (α : ℂ) + (k₁ : ℂ))) ∧
      psiLaplaceTransform ψ 0 (fun t ↦ (B t : ℂ)) s =
        (B₀ : ℂ) * (s ^ ((β : ℂ) - 1) / (s ^ (β : ℂ) + (k₂ : ℂ))) +
          (k₁ : ℂ) * ((A₀ : ℂ) * (s ^ ((α : ℂ) - 1) / (s ^ (α : ℂ) + (k₁ : ℂ)))) /
            (s ^ (β : ℂ) + (k₂ : ℂ)) := by
  obtain ⟨hA0, hB0, hAeq, hBeq⟩ := isBloodAlcoholSolution_iff.mp hsol
  have hs_pos : 0 < s.re := lt_of_le_of_lt (le_max_right _ _) hs
  have hs_ne : s ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hs_pos; exact lt_irrefl 0 hs_pos
  have hfltA := psiLaplaceTransform_psiCaputoDeriv hψ hα hs hA_ac hA_exp
  have hsumA :
      ∑ k ∈ Finset.range (Nat.ceil α),
        s ^ (-(k : ℂ) - 1) * ((iteratedPsiDeriv k ψ A 0 : ℝ) : ℂ) =
      s ^ (-1 : ℂ) * (A₀ : ℂ) := by
    rw [Finset.sum_eq_single 0]
    · simp [iteratedPsiDeriv_zero, hA0]
    · intro k hk hne
      rw [hA_init k (Nat.one_le_iff_ne_zero.mpr hne) (Finset.mem_range.mp hk)]
      simp
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.ceil_pos.mpr hα)) h0
  have heqA := hfltA.2.2
  rw [hsumA] at heqA
  have hcongrA : EqOn (fun t ↦ ((psiCaputoDeriv α 0 ψ A t : ℝ) : ℂ))
      (fun t ↦ -(k₁ : ℂ) * (A t : ℂ)) (Ioi 0) := fun t ht ↦ by
    simp only [hAeq t ht, Complex.ofReal_mul, Complex.ofReal_neg]
  rw [psiLaplaceTransform_congr hcongrA s, psiLaplaceTransform_const_mul] at heqA
  have hrpA : s ^ (α : ℂ) * s ^ (-1 : ℂ) = s ^ ((α : ℂ) - 1) := by
    rw [← Complex.cpow_add _ _ hs_ne, sub_eq_add_neg]
  have halgA : (s ^ (α : ℂ) + (k₁ : ℂ)) * psiLaplaceTransform ψ 0 (fun t ↦ (A t : ℂ)) s =
      (A₀ : ℂ) * s ^ ((α : ℂ) - 1) := by
    rw [mul_sub, ← mul_assoc, hrpA] at heqA
    linear_combination -heqA
  have hlapA : psiLaplaceTransform ψ 0 (fun t ↦ (A t : ℂ)) s =
      (A₀ : ℂ) * (s ^ ((α : ℂ) - 1) / (s ^ (α : ℂ) + (k₁ : ℂ))) := by
    rw [mul_div_assoc', eq_div_iff hdenA, mul_comm]
    exact halgA
  have hfltB := psiLaplaceTransform_psiCaputoDeriv hψ hβ hs hB_ac hB_exp
  have hsumB :
      ∑ k ∈ Finset.range (Nat.ceil β),
        s ^ (-(k : ℂ) - 1) * ((iteratedPsiDeriv k ψ B 0 : ℝ) : ℂ) =
      s ^ (-1 : ℂ) * (B₀ : ℂ) := by
    rw [Finset.sum_eq_single 0]
    · simp [iteratedPsiDeriv_zero, hB0]
    · intro k hk hne
      rw [hB_init k (Nat.one_le_iff_ne_zero.mpr hne) (Finset.mem_range.mp hk)]
      simp
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.ceil_pos.mpr hβ)) h0
  have heqB := hfltB.2.2
  rw [hsumB] at heqB
  have hcongrB : EqOn (fun t ↦ ((psiCaputoDeriv β 0 ψ B t : ℝ) : ℂ))
      (fun t ↦ (k₁ : ℂ) * (A t : ℂ) - (k₂ : ℂ) * (B t : ℂ)) (Ioi 0) := fun t ht ↦ by
    simp only [hBeq t ht, Complex.ofReal_sub, Complex.ofReal_mul]
  have hA_int_s : PsiLaplaceIntegrableComplex ψ 0 (fun t ↦ (k₁ : ℂ) * (A t : ℂ)) s := by
    have hi := psiLaplaceIntegrableComplex_iff.mp hfltA.1
    rw [psiLaplaceIntegrableComplex_iff]
    exact IntegrableOn.congr_fun (hi.const_mul (k₁ : ℂ)) (fun t _ ↦ by ring) measurableSet_Ioi
  have hB_int_s : PsiLaplaceIntegrableComplex ψ 0 (fun t ↦ (k₂ : ℂ) * (B t : ℂ)) s := by
    have hi := psiLaplaceIntegrableComplex_iff.mp hfltB.1
    rw [psiLaplaceIntegrableComplex_iff]
    exact IntegrableOn.congr_fun (hi.const_mul (k₂ : ℂ)) (fun t _ ↦ by ring) measurableSet_Ioi
  rw [psiLaplaceTransform_congr hcongrB s, psiLaplaceTransform_sub hA_int_s hB_int_s,
    psiLaplaceTransform_const_mul, psiLaplaceTransform_const_mul, hlapA] at heqB
  have hrpB : s ^ (β : ℂ) * s ^ (-1 : ℂ) = s ^ ((β : ℂ) - 1) := by
    rw [← Complex.cpow_add _ _ hs_ne, sub_eq_add_neg]
  have halgB : (s ^ (β : ℂ) + (k₂ : ℂ)) * psiLaplaceTransform ψ 0 (fun t ↦ (B t : ℂ)) s =
      (B₀ : ℂ) * s ^ ((β : ℂ) - 1) +
        (k₁ : ℂ) * ((A₀ : ℂ) * (s ^ ((α : ℂ) - 1) / (s ^ (α : ℂ) + (k₁ : ℂ)))) := by
    rw [mul_sub, ← mul_assoc (s ^ (β : ℂ)), hrpB] at heqB
    linear_combination -heqB
  have hlapB : psiLaplaceTransform ψ 0 (fun t ↦ (B t : ℂ)) s =
      (B₀ : ℂ) * (s ^ ((β : ℂ) - 1) / (s ^ (β : ℂ) + (k₂ : ℂ))) +
        (k₁ : ℂ) * ((A₀ : ℂ) * (s ^ ((α : ℂ) - 1) / (s ^ (α : ℂ) + (k₁ : ℂ)))) /
          (s ^ (β : ℂ) + (k₂ : ℂ)) := by
    have hdiv : psiLaplaceTransform ψ 0 (fun t ↦ (B t : ℂ)) s =
        ((B₀ : ℂ) * s ^ ((β : ℂ) - 1) +
          (k₁ : ℂ) * ((A₀ : ℂ) * (s ^ ((α : ℂ) - 1) / (s ^ (α : ℂ) + (k₁ : ℂ))))) /
          (s ^ (β : ℂ) + (k₂ : ℂ)) := by
      rw [eq_div_iff hdenB, mul_comm]
      exact halgB
    rw [hdiv]
    simp only [div_eq_mul_inv]
    ring
  exact ⟨hfltA.1, hfltB.1, hlapA, hlapB⟩

private lemma continuousOn_Ici_of_forall_isAbsContOn {a : ℝ} {f : ℝ → ℝ}
    (hf : ∀ b > a, IsAbsContOn f a b) : ContinuousOn f (Ici a) := by
  intro t ht
  have hb : a < t + 1 := by linarith [mem_Ici.mp ht]
  have hc := (hf (t + 1) hb).continuousOn.continuousWithinAt ⟨mem_Ici.mp ht, by linarith⟩
  have hnhds : Icc a (t + 1) ∈ 𝓝[Ici a] t := by
    rw [mem_nhdsWithin]
    exact ⟨Iio (t + 1), isOpen_Iio, by simp, fun x hx ↦ ⟨hx.2, hx.1.le⟩⟩
  exact hc.mono_of_mem_nhdsWithin hnhds

/-- **Theorem 11, Lerch uniqueness under full $AC_\psi^n$ and $\psi$-exponential order
hypotheses**: if $(A, B)$ solves Eq. (9) for $\alpha, \beta > 0$, satisfies
$A \in AC_\psi^{\lceil\alpha\rceil}[0, b]$ and $B \in AC_\psi^{\lceil\beta\rceil}[0, b]$ for all
$b > 0$, has $\psi$-exponential order $c$ on all $\psi$-derivatives up to $\lceil\alpha\rceil$
and $\lceil\beta\rceil$, and has vanishing higher-order initial $\psi$-derivatives, then $A$ and
$B$ agree on $[0, \infty)$ with `stomachAlcohol` Eq. (10) and `bloodAlcohol` Eq. (11). -/
theorem theorem_new_uniqueness_of_isPsiAbsContOn {α β k₁ k₂ A₀ B₀ c : ℝ} {ψ A B : ℝ → ℝ}
    (hψ : IsPsiScaleOnIci 0 ψ) (hα : 0 < α) (hβ : 0 < β)
    (hsol : IsBloodAlcoholSolution α β k₁ k₂ A₀ B₀ ψ A B)
    (hA_ac : ∀ b > (0 : ℝ), IsPsiAbsContOn (Nat.ceil α) ψ A 0 b)
    (hB_ac : ∀ b > (0 : ℝ), IsPsiAbsContOn (Nat.ceil β) ψ B 0 b)
    (hA_exp : ∀ k ≤ Nat.ceil α, IsPsiExpOrder ψ c (iteratedPsiDeriv k ψ A))
    (hB_exp : ∀ k ≤ Nat.ceil β, IsPsiExpOrder ψ c (iteratedPsiDeriv k ψ B))
    (hA_init : ∀ k, 1 ≤ k → k < Nat.ceil α → iteratedPsiDeriv k ψ A 0 = 0)
    (hB_init : ∀ k, 1 ≤ k → k < Nat.ceil β → iteratedPsiDeriv k ψ B 0 = 0) :
    EqOn A (stomachAlcohol α k₁ A₀ ψ) (Ici 0) ∧
      EqOn B (bloodAlcohol α β k₁ k₂ A₀ B₀ ψ) (Ici 0) := by
  have hA0_cont : ContinuousOn A (Ici 0) := by
    refine continuousOn_Ici_of_forall_isAbsContOn fun b hb ↦ ?_
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.mpr hα).ne'
    have hfb := hA_ac b hb
    rw [hm] at hfb
    simpa only [iteratedPsiDeriv_zero] using hfb.isAbsContOn (Nat.zero_le m)
  have hB0_cont : ContinuousOn B (Ici 0) := by
    refine continuousOn_Ici_of_forall_isAbsContOn fun b hb ↦ ?_
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.mpr hβ).ne'
    have hfb := hB_ac b hb
    rw [hm] at hfb
    simpa only [iteratedPsiDeriv_zero] using hfb.isAbsContOn (Nat.zero_le m)
  let s₁ : ℝ := max (max (c + 1) 1) (max ((|k₁| + 1) ^ (1 / α)) ((|k₂| + 1) ^ (1 / β)))
  have hs₁_gt_c : max c 0 < s₁ := by
    have h1 : c < c + 1 := by linarith
    have h2 : max c 0 < max (c + 1) 1 := max_lt_max h1 zero_lt_one
    exact lt_of_lt_of_le h2 (le_max_left _ _)
  have hs₁_pos : 0 < s₁ := lt_of_le_of_lt (le_max_right c 0) hs₁_gt_c
  have hk₁_lt : ∀ s ≥ s₁, |k₁| < s ^ α := fun s hs ↦ by
    have hbase : (|k₁| + 1) ^ (1 / α) ≤ s :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hs
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hbase hα.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one] at hpow
    linarith
  have hk₂_lt : ∀ s ≥ s₁, |k₂| < s ^ β := fun s hs ↦ by
    have hbase : (|k₂| + 1) ^ (1 / β) ≤ s :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hs
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hbase hβ.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ.ne', Real.rpow_one] at hpow
    linarith
  have hcomplex : ∀ s ≥ s₁,
      PsiLaplaceIntegrable ψ 0 A s ∧ PsiLaplaceIntegrable ψ 0 B s ∧
      realPsiLaplaceTransform ψ 0 A s =
        realPsiLaplaceTransform ψ 0 (stomachAlcohol α k₁ A₀ ψ) s ∧
      realPsiLaplaceTransform ψ 0 B s =
        realPsiLaplaceTransform ψ 0 (bloodAlcohol α β k₁ k₂ A₀ B₀ ψ) s := fun s hs ↦ by
    have hs_pos : 0 < s := lt_of_lt_of_le hs₁_pos hs
    have hs_gt : max c 0 < (s : ℂ).re := by simpa using lt_of_lt_of_le hs₁_gt_c hs
    have hdenA_real : s ^ α + k₁ ≠ 0 := by
      have := lt_of_le_of_lt (neg_le_abs k₁) (hk₁_lt s hs)
      linarith
    have hdenB_real : s ^ β + k₂ ≠ 0 := by
      have := lt_of_le_of_lt (neg_le_abs k₂) (hk₂_lt s hs)
      linarith
    have hdenA : (s : ℂ) ^ (α : ℂ) + (k₁ : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_cpow hs_pos.le, ← Complex.ofReal_add]
      exact Complex.ofReal_ne_zero.mpr hdenA_real
    have hdenB : (s : ℂ) ^ (β : ℂ) + (k₂ : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_cpow hs_pos.le, ← Complex.ofReal_add]
      exact Complex.ofReal_ne_zero.mpr hdenB_real
    have hc := theorem_new_psiLaplaceTransform_of_isPsiAbsContOn hψ hα hβ hsol hA_ac hB_ac
      hA_exp hB_exp hA_init hB_init hs_gt hdenA hdenB
    refine ⟨psiLaplaceIntegrableComplex_ofReal_iff.mp hc.1,
      psiLaplaceIntegrableComplex_ofReal_iff.mp hc.2.1, ?_, ?_⟩
    · apply Complex.ofReal_injective
      rw [← psiLaplaceTransform_ofReal_eq, hc.2.2.1,
        (realPsiLaplaceTransform_stomachAlcohol hψ hα hs_pos (hk₁_lt s hs)).2]
      rw [show ((α : ℂ) - 1) = ((α - 1 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow hs_pos.le, ← Complex.ofReal_cpow hs_pos.le]
      push_cast; ring
    · apply Complex.ofReal_injective
      rw [← psiLaplaceTransform_ofReal_eq, hc.2.2.2,
        (realPsiLaplaceTransform_bloodAlcohol hψ hα hβ hs_pos (hk₁_lt s hs) (hk₂_lt s hs)).2]
      rw [show ((α : ℂ) - 1) = ((α - 1 : ℝ) : ℂ) by push_cast; ring,
        show ((β : ℂ) - 1) = ((β - 1 : ℝ) : ℂ) by push_cast; ring]
      simp only [← Complex.ofReal_cpow hs_pos.le]
      push_cast; ring
  have hA_eq : EqOn A (stomachAlcohol α k₁ A₀ ψ) (Ici 0) :=
    eqOn_of_realPsiLaplaceTransform_eq hψ hA0_cont (continuousOn_stomachAlcohol hα k₁ A₀ hψ)
      (hcomplex s₁ le_rfl).1
      (realPsiLaplaceTransform_stomachAlcohol hψ hα hs₁_pos (hk₁_lt s₁ le_rfl)).1
      fun s hs ↦ (hcomplex s hs).2.2.1
  have hB_eq : EqOn B (bloodAlcohol α β k₁ k₂ A₀ B₀ ψ) (Ici 0) :=
    eqOn_of_realPsiLaplaceTransform_eq hψ hB0_cont (continuousOn_bloodAlcohol hα hβ k₁ k₂ A₀ B₀ hψ)
      (hcomplex s₁ le_rfl).2.1
      (realPsiLaplaceTransform_bloodAlcohol hψ hα hβ hs₁_pos
        (hk₁_lt s₁ le_rfl) (hk₂_lt s₁ le_rfl)).1
      fun s hs ↦ (hcomplex s hs).2.2.2
  exact ⟨hA_eq, hB_eq⟩

/-- **Theorem 11, Lerch uniqueness for $\alpha, \beta \in (0, 1]$ under $AC[0, b]$ and
$\psi$-exponential order hypotheses**: when $\alpha, \beta \le 1$, any solution $(A, B)$ with
$A, B \in AC[0, b]$ ($\forall b > 0$) and $A, \delta_\psi A, B, \delta_\psi B$ of $\psi$-exponential
order $c$ is uniquely determined by $A(0) = A_0$ and $B(0) = B_0$. -/
theorem theorem_new_uniqueness_le_one_of_isAbsContOn {α β k₁ k₂ A₀ B₀ c : ℝ} {ψ A B : ℝ → ℝ}
    (hψ : IsPsiScaleOnIci 0 ψ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hsol : IsBloodAlcoholSolution α β k₁ k₂ A₀ B₀ ψ A B)
    (hA_ac : ∀ b > (0 : ℝ), IsAbsContOn A 0 b)
    (hB_ac : ∀ b > (0 : ℝ), IsAbsContOn B 0 b)
    (hA_exp : IsPsiExpOrder ψ c A) (hdA_exp : IsPsiExpOrder ψ c (psiDeriv ψ A))
    (hB_exp : IsPsiExpOrder ψ c B) (hdB_exp : IsPsiExpOrder ψ c (psiDeriv ψ B)) :
    EqOn A (stomachAlcohol α k₁ A₀ ψ) (Ici 0) ∧
      EqOn B (bloodAlcohol α β k₁ k₂ A₀ B₀ ψ) (Ici 0) := by
  have hca : Nat.ceil α = 1 :=
    le_antisymm (Nat.ceil_le.mpr (by exact_mod_cast hα1)) (Nat.ceil_pos.mpr hα0)
  have hcb : Nat.ceil β = 1 :=
    le_antisymm (Nat.ceil_le.mpr (by exact_mod_cast hβ1)) (Nat.ceil_pos.mpr hβ0)
  refine theorem_new_uniqueness_of_isPsiAbsContOn (c := c) hψ hα0 hβ0 hsol
    (fun b hb ↦ by rw [hca, isPsiAbsContOn_one_iff]; exact hA_ac b hb)
    (fun b hb ↦ by rw [hcb, isPsiAbsContOn_one_iff]; exact hB_ac b hb)
    (fun k hk ↦ ?_) (fun k hk ↦ ?_)
    (fun k hk1 hk2 ↦ by omega) (fun k hk1 hk2 ↦ by omega)
  · rw [hca] at hk
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · simpa only [iteratedPsiDeriv_zero] using hA_exp
    · simpa only [iteratedPsiDeriv_one] using hdA_exp
  · rw [hcb] at hk
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · simpa only [iteratedPsiDeriv_zero] using hB_exp
    · simpa only [iteratedPsiDeriv_one] using hdB_exp

end MainTheorem

end Papers.arxiv_2402_10319
