module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bryn Davies, Silvio Barandun, Erik Orvehed
   Hiltunen, Richard V. Craster, Habib Ammari, "A two-scale effective model for defect-induced
   localization transitions in non-Hermitian systems", arXiv:2403.12546 (v1),
   https://arxiv.org/abs/2403.12546. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Papers.arxiv_2403_12546.Defs
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Two-Scale Effective Model for Defect-Induced Localization

Exact critical defect eigenmodes $U^{\pm}$ at $d = \pm 2\sinh\gamma$, two-scale Taylor expansion
and $O(1)$, $O(\epsilon)$, $O(\epsilon^2)$ hierarchy, weak distributional $\delta$-potential
Schrödinger equation, decay/$L^2$ dichotomy iff $\alpha > 0$, Fourier transform of the envelope
$f(\eta) = \exp(-\frac{\alpha}{2\cosh\gamma}\lvert\eta\rvert)$, and
$E^{(1)} = \pm\alpha\tanh\gamma$.

## Source correspondence

- `combined_for_arXiv.tex:156-162`: `hatanoNelsonOp_modifiedStandingModePlus`,
  `hatanoNelsonOp_modifiedStandingModeMinus`, `abs_modifiedStandingModePlus_of_nonpos`,
  `abs_modifiedStandingModePlus_of_pos`, `abs_modifiedStandingModeMinus_of_nonpos`,
  `abs_modifiedStandingModeMinus_of_pos`.
- `combined_for_arXiv.tex:255-330` (`\label{eq:psi-1asym}`--`\label{eq:effectivepos}`):
  `twoScale_taylor_minus`, `twoScale_taylor_plus`, `leading_order_twoScale_plus`,
  `first_order_solvability_plus`, `second_order_operator_plus`.
- `combined_for_arXiv.tex:332-396` (`\label{eq:fsolnpos}`--`\label{eq:firstderiv}`):
  `effectiveSchrodinger_weak_solution`, `effectiveEnvelope_tendsto_zero_iff`,
  `effectiveEnvelope_integrable_sq_iff`, `effectiveEnvelope_energy_identity`,
  `effectiveSchrodinger_energy_implies_alpha_pos`, `effectiveEnvelope_fourierTransform`,
  `first_order_eigenvalue_from_envelope_plus`.
- `combined_for_arXiv.tex:400-465` (`\label{eq:diffneg}`--`\label{eq:effectiveneg}`):
  `leading_order_twoScale_minus`, `first_order_solvability_minus`,
  `second_order_operator_minus`, `first_order_eigenvalue_from_envelope_minus`.
-/

namespace Papers.arxiv_2403_12546

public section

/-! ### Exact Critical Defect Eigenmodes $U^+$ and $U^-$ -/

private lemma exp_neg_gamma_mul_two_gamma (γ : ℝ) :
    Real.exp (-γ) * Real.exp (2 * γ) = Real.exp γ := by rw [← Real.exp_add]; ring_nf

private lemma exp_gamma_mul_neg_two_gamma (γ : ℝ) :
    Real.exp γ * Real.exp (-2 * γ) = Real.exp (-γ) := by rw [← Real.exp_add]; ring_nf

private lemma exp_neg_two_mul_zpow_sub_one (γ : ℝ) (n : ℤ) :
    (Real.exp (-2 * γ)) ^ (n - 1) = Real.exp (2 * γ) * (Real.exp (-2 * γ)) ^ n := by
  rw [sub_eq_add_neg, zpow_add₀ (Real.exp_ne_zero _), zpow_neg_one, ← Real.exp_neg]; ring_nf

private lemma exp_neg_two_mul_zpow_add_one (γ : ℝ) (n : ℤ) :
    (Real.exp (-2 * γ)) ^ (n + 1) = Real.exp (-2 * γ) * (Real.exp (-2 * γ)) ^ n := by
  rw [zpow_add₀ (Real.exp_ne_zero _), zpow_one]; ring

private lemma neg_exp_neg_two_mul_zpow_sub_one (γ : ℝ) (n : ℤ) :
    (-Real.exp (-2 * γ)) ^ (n - 1) = -Real.exp (2 * γ) * (-Real.exp (-2 * γ)) ^ n := by
  rw [sub_eq_add_neg, zpow_add₀ (neg_ne_zero.mpr (Real.exp_ne_zero _)), zpow_neg_one,
    inv_neg, ← Real.exp_neg]; ring_nf

private lemma neg_exp_neg_two_mul_zpow_add_one (γ : ℝ) (n : ℤ) :
    (-Real.exp (-2 * γ)) ^ (n + 1) = -Real.exp (-2 * γ) * (-Real.exp (-2 * γ)) ^ n := by
  rw [zpow_add₀ (neg_ne_zero.mpr (Real.exp_ne_zero _)), zpow_one]; ring

private lemma neg_one_zpow_sub_one (n : ℤ) : (-1 : ℝ) ^ (n - 1) = -(-1 : ℝ) ^ n := by
  rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_neg_one]; ring

private lemma neg_one_zpow_add_one (n : ℤ) : (-1 : ℝ) ^ (n + 1) = -(-1 : ℝ) ^ n := by
  rw [zpow_add₀ (by norm_num), zpow_one]; ring

/-- The modified standing mode $U^+$ is an exact eigenmode of the Hatano-Nelson operator with
positive critical defect $d = 2\sinh\gamma$ and eigenvalue $E = v + 2\cosh\gamma$. -/
theorem hatanoNelsonOp_modifiedStandingModePlus (v γ : ℝ) (n : ℤ) :
    hatanoNelsonOp (defectPotential v (2 * Real.sinh γ)) γ (modifiedStandingModePlus γ) n =
      (v + 2 * Real.cosh γ) * modifiedStandingModePlus γ n := by
  rw [hatanoNelsonOp_apply]
  rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
  · rw [defectPotential_of_ne _ _ (ne_of_lt hn_neg),
      modifiedStandingModePlus_of_nonpos γ (le_of_lt hn_neg),
      modifiedStandingModePlus_of_nonpos γ (by omega),
      modifiedStandingModePlus_of_nonpos γ (by omega), two_mul_cosh]; ring
  · simp only [zero_sub, zero_add]
    rw [defectPotential_zero, modifiedStandingModePlus_of_nonpos γ le_rfl,
      modifiedStandingModePlus_of_nonpos γ (by decide),
      modifiedStandingModePlus_of_pos γ (by decide), zpow_one, two_mul_sinh, two_mul_cosh,
      exp_gamma_mul_neg_two_gamma]; ring
  · rw [defectPotential_of_ne _ _ (ne_of_gt hn_pos),
      modifiedStandingModePlus_of_pos γ hn_pos, modifiedStandingModePlus_of_nonneg γ (by omega),
      modifiedStandingModePlus_of_pos γ (by omega), exp_neg_two_mul_zpow_sub_one,
      exp_neg_two_mul_zpow_add_one, two_mul_cosh]
    calc
      v * Real.exp (-2 * γ) ^ n + Real.exp (-γ) * (Real.exp (2 * γ) * Real.exp (-2 * γ) ^ n) +
          Real.exp γ * (Real.exp (-2 * γ) * Real.exp (-2 * γ) ^ n)
        = (v + Real.exp (-γ) * Real.exp (2 * γ) + Real.exp γ * Real.exp (-2 * γ)) *
            Real.exp (-2 * γ) ^ n := by ring
      _ = (v + (Real.exp γ + Real.exp (-γ))) * Real.exp (-2 * γ) ^ n := by
          rw [exp_neg_gamma_mul_two_gamma, exp_gamma_mul_neg_two_gamma]; ring

/-- The modified standing mode $U^-$ is an exact eigenmode of the Hatano-Nelson operator with
negative critical defect $d = -2\sinh\gamma$ and eigenvalue $E = v - 2\cosh\gamma$. -/
theorem hatanoNelsonOp_modifiedStandingModeMinus (v γ : ℝ) (n : ℤ) :
    hatanoNelsonOp (defectPotential v (-2 * Real.sinh γ)) γ (modifiedStandingModeMinus γ) n =
      (v - 2 * Real.cosh γ) * modifiedStandingModeMinus γ n := by
  rw [hatanoNelsonOp_apply]
  rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
  · rw [defectPotential_of_ne _ _ (ne_of_lt hn_neg),
      modifiedStandingModeMinus_of_nonpos γ (le_of_lt hn_neg),
      modifiedStandingModeMinus_of_nonpos γ (by omega),
      modifiedStandingModeMinus_of_nonpos γ (by omega),
      neg_one_zpow_sub_one, neg_one_zpow_add_one, two_mul_cosh]; ring
  · simp only [zero_sub, zero_add]
    rw [defectPotential_zero, modifiedStandingModeMinus_of_nonpos γ le_rfl,
      modifiedStandingModeMinus_of_nonpos γ (by decide),
      modifiedStandingModeMinus_of_pos γ (by decide),
      zpow_zero, zpow_neg_one, zpow_one, Real.sinh_eq, Real.cosh_eq]
    linarith [exp_gamma_mul_neg_two_gamma γ]
  · rw [defectPotential_of_ne _ _ (ne_of_gt hn_pos),
      modifiedStandingModeMinus_of_pos γ hn_pos, modifiedStandingModeMinus_of_nonneg γ (by omega),
      modifiedStandingModeMinus_of_pos γ (by omega), neg_exp_neg_two_mul_zpow_sub_one,
      neg_exp_neg_two_mul_zpow_add_one, two_mul_cosh]
    calc
      v * (-Real.exp (-2 * γ)) ^ n +
          Real.exp (-γ) * (-Real.exp (2 * γ) * (-Real.exp (-2 * γ)) ^ n) +
          Real.exp γ * (-Real.exp (-2 * γ) * (-Real.exp (-2 * γ)) ^ n)
        = (v - Real.exp (-γ) * Real.exp (2 * γ) - Real.exp γ * Real.exp (-2 * γ)) *
            (-Real.exp (-2 * γ)) ^ n := by ring
      _ = (v - (Real.exp γ + Real.exp (-γ))) * (-Real.exp (-2 * γ)) ^ n := by
          rw [exp_neg_gamma_mul_two_gamma, exp_gamma_mul_neg_two_gamma]; ring

/-- Modulus of $U^+(n)$ for $n \le 0$. -/
theorem abs_modifiedStandingModePlus_of_nonpos (γ : ℝ) {n : ℤ} (hn : n ≤ 0) :
    |modifiedStandingModePlus γ n| = 1 := by rw [modifiedStandingModePlus_of_nonpos γ hn, abs_one]

/-- Modulus of $U^+(n)$ for $n > 0$. -/
theorem abs_modifiedStandingModePlus_of_pos (γ : ℝ) {n : ℤ} (hn : 0 < n) :
    |modifiedStandingModePlus γ n| = Real.exp (-2 * γ * n) := by
  rw [modifiedStandingModePlus_of_pos γ hn, abs_zpow, abs_of_pos (Real.exp_pos _)]
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hn)
  rw [zpow_natCast, ← Real.exp_nat_mul]; congr 1; push_cast; ring

/-- Modulus of $U^-(n)$ for $n \le 0$. -/
theorem abs_modifiedStandingModeMinus_of_nonpos (γ : ℝ) {n : ℤ} (hn : n ≤ 0) :
    |modifiedStandingModeMinus γ n| = 1 := by
  rw [modifiedStandingModeMinus_of_nonpos γ hn, abs_zpow, abs_neg, abs_one, one_zpow]

/-- Modulus of $U^-(n)$ for $n > 0$. -/
theorem abs_modifiedStandingModeMinus_of_pos (γ : ℝ) {n : ℤ} (hn : 0 < n) :
    |modifiedStandingModeMinus γ n| = Real.exp (-2 * γ * n) := by
  rw [modifiedStandingModeMinus_of_pos γ hn, abs_zpow, abs_neg, abs_of_pos (Real.exp_pos _)]
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hn)
  rw [zpow_natCast, ← Real.exp_nat_mul]; congr 1; push_cast; ring

/-- $U^+(n) \ne 0$ for every $n \in \mathbb{Z}$. -/
theorem modifiedStandingModePlus_ne_zero (γ : ℝ) (n : ℤ) :
    modifiedStandingModePlus γ n ≠ 0 := by
  rcases le_or_gt n 0 with hn | hn
  · rw [modifiedStandingModePlus_of_nonpos γ hn]; exact one_ne_zero
  · rw [modifiedStandingModePlus_of_pos γ hn]; exact zpow_ne_zero n (Real.exp_ne_zero _)

/-- $U^-(n) \ne 0$ for every $n \in \mathbb{Z}$. -/
theorem modifiedStandingModeMinus_ne_zero (γ : ℝ) (n : ℤ) :
    modifiedStandingModeMinus γ n ≠ 0 := by
  rcases le_or_gt n 0 with hn | hn
  · rw [modifiedStandingModeMinus_of_nonpos γ hn]; exact zpow_ne_zero n (by norm_num)
  · rw [modifiedStandingModeMinus_of_pos γ hn]
    exact zpow_ne_zero n (neg_ne_zero.mpr (Real.exp_ne_zero _))

/-! ### Two-Scale Taylor Expansion and Asymptotic Hierarchy -/

private lemma twoScale_taylor_shift {g : ℝ → ℝ} {M : ℝ} (hg : ContDiff ℝ 3 g)
    (hM : ∀ x, ‖iteratedDeriv 3 g x‖ ≤ M) (η δ : ℝ) :
    |g (η + δ) - (g η + δ * deriv g η + (1 / 2 : ℝ) * δ ^ 2 * iteratedDeriv 2 g η)| ≤
      M / 6 * |δ| ^ 3 := by
  have h2 : iteratedDeriv 2 g η = deriv (deriv g) η := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hbound := TauCeti.abs_sub_taylorWithinEval_le (f := g) (n := 2) (M := M) (x₀ := η)
    (x := η + δ) (fun t _ ↦ hg.contDiffAt) (fun t _ ↦ by simpa [Real.norm_eq_abs] using hM t)
  rw [TauCeti.taylorWithinEval_univ_two, ← h2] at hbound
  have hpoly :
      g η + deriv g η * (η + δ - η) + 1 / 2 * iteratedDeriv 2 g η * (η + δ - η) ^ 2 =
        g η + δ * deriv g η + (1 / 2 : ℝ) * δ ^ 2 * iteratedDeriv 2 g η := by ring
  have hrem : M * |η + δ - η| ^ (2 + 1) / ((2 + 1 : ℕ).factorial : ℝ) = M / 6 * |δ| ^ 3 := by
    have habs : |η + δ - η| = |δ| := by ring_nf
    rw [habs]; norm_num [Nat.factorial]; ring
  rw [hpoly, hrem] at hbound; exact hbound

/-- Second-order Taylor expansion for $g(\eta + \epsilon)$ with $O(\epsilon^3)$ remainder bound. -/
theorem twoScale_taylor_plus {g : ℝ → ℝ} {M : ℝ} (hg : ContDiff ℝ 3 g)
    (hM : ∀ x, ‖iteratedDeriv 3 g x‖ ≤ M) (η ε : ℝ) :
    |g (η + ε) - (g η + ε * deriv g η + (1 / 2 : ℝ) * ε ^ 2 * iteratedDeriv 2 g η)| ≤
      M / 6 * |ε| ^ 3 :=
  twoScale_taylor_shift hg hM η ε

/-- Second-order Taylor expansion for $g(\eta - \epsilon)$ with $O(\epsilon^3)$ remainder bound. -/
theorem twoScale_taylor_minus {g : ℝ → ℝ} {M : ℝ} (hg : ContDiff ℝ 3 g)
    (hM : ∀ x, ‖iteratedDeriv 3 g x‖ ≤ M) (η ε : ℝ) :
    |g (η - ε) - (g η - ε * deriv g η + (1 / 2 : ℝ) * ε ^ 2 * iteratedDeriv 2 g η)| ≤
      M / 6 * |ε| ^ 3 := by
  have h := twoScale_taylor_shift hg hM η (-ε)
  have h1 : g (η + -ε) = g (η - ε) := by rw [← sub_eq_add_neg]
  have h2 :
      g η + -ε * deriv g η + (1 / 2 : ℝ) * (-ε) ^ 2 * iteratedDeriv 2 g η =
        g η - ε * deriv g η + (1 / 2 : ℝ) * ε ^ 2 * iteratedDeriv 2 g η := by ring
  rw [h1, h2, abs_neg] at h; exact h

/-- Leading-order $O(1)$ two-scale balance for $\Psi^{(0)}(\eta, n) = f(\eta) U^+(n)$ at
$E^{(0)} = v + 2\cosh\gamma$. -/
theorem leading_order_twoScale_plus (v γ : ℝ) (f : ℝ → ℝ) (η : ℝ) (n : ℤ) :
    hatanoNelsonOp (defectPotential v (2 * Real.sinh γ)) γ
      (fun m ↦ f η * modifiedStandingModePlus γ m) n =
      (v + 2 * Real.cosh γ) * (f η * modifiedStandingModePlus γ n) := by
  have hmode := hatanoNelsonOp_modifiedStandingModePlus v γ n
  rw [hatanoNelsonOp_apply] at hmode ⊢
  calc
    defectPotential v (2 * Real.sinh γ) n * (f η * modifiedStandingModePlus γ n) +
        Real.exp (-γ) * (f η * modifiedStandingModePlus γ (n - 1)) +
        Real.exp γ * (f η * modifiedStandingModePlus γ (n + 1))
      = f η * (defectPotential v (2 * Real.sinh γ) n * modifiedStandingModePlus γ n +
          Real.exp (-γ) * modifiedStandingModePlus γ (n - 1) +
          Real.exp γ * modifiedStandingModePlus γ (n + 1)) := by ring
    _ = (v + 2 * Real.cosh γ) * (f η * modifiedStandingModePlus γ n) := by rw [hmode]; ring

/-- Leading-order $O(1)$ two-scale balance for $\Psi^{(0)}(\eta, n) = f(\eta) U^-(n)$ at
$E^{(0)} = v - 2\cosh\gamma$. -/
theorem leading_order_twoScale_minus (v γ : ℝ) (f : ℝ → ℝ) (η : ℝ) (n : ℤ) :
    hatanoNelsonOp (defectPotential v (-2 * Real.sinh γ)) γ
      (fun m ↦ f η * modifiedStandingModeMinus γ m) n =
      (v - 2 * Real.cosh γ) * (f η * modifiedStandingModeMinus γ n) := by
  have hmode := hatanoNelsonOp_modifiedStandingModeMinus v γ n
  rw [hatanoNelsonOp_apply] at hmode ⊢
  calc
    defectPotential v (-2 * Real.sinh γ) n * (f η * modifiedStandingModeMinus γ n) +
        Real.exp (-γ) * (f η * modifiedStandingModeMinus γ (n - 1)) +
        Real.exp γ * (f η * modifiedStandingModeMinus γ (n + 1))
      = f η * (defectPotential v (-2 * Real.sinh γ) n * modifiedStandingModeMinus γ n +
          Real.exp (-γ) * modifiedStandingModeMinus γ (n - 1) +
          Real.exp γ * modifiedStandingModeMinus γ (n + 1)) := by ring
    _ = (v - 2 * Real.cosh γ) * (f η * modifiedStandingModeMinus γ n) := by rw [hmode]; ring

private lemma skew_hop_combo (γ c u : ℝ) :
    -Real.exp (-γ) * (c * (Real.exp (2 * γ) * u)) +
        Real.exp γ * (c * (Real.exp (-2 * γ) * u)) =
      -(2 * Real.sinh γ * c) * u := by
  calc
    -Real.exp (-γ) * (c * (Real.exp (2 * γ) * u)) +
        Real.exp γ * (c * (Real.exp (-2 * γ) * u))
      = (-(Real.exp (-γ) * Real.exp (2 * γ)) + Real.exp γ * Real.exp (-2 * γ)) * c * u := by ring
    _ = -(2 * Real.sinh γ * c) * u := by
        rw [exp_neg_gamma_mul_two_gamma, exp_gamma_mul_neg_two_gamma, two_mul_sinh]; ring

private lemma sym_hop_combo (γ c u : ℝ) :
    (1 / 2 : ℝ) * Real.exp (-γ) * (c * (Real.exp (2 * γ) * u)) +
        (1 / 2 : ℝ) * Real.exp γ * (c * (Real.exp (-2 * γ) * u)) =
      Real.cosh γ * c * u := by
  calc
    (1 / 2 : ℝ) * Real.exp (-γ) * (c * (Real.exp (2 * γ) * u)) +
        (1 / 2 : ℝ) * Real.exp γ * (c * (Real.exp (-2 * γ) * u))
      = (1 / 2 : ℝ) * (Real.exp (-γ) * Real.exp (2 * γ) + Real.exp γ * Real.exp (-2 * γ)) *
          c * u := by ring
    _ = Real.cosh γ * c * u := by
        rw [exp_neg_gamma_mul_two_gamma, exp_gamma_mul_neg_two_gamma, Real.cosh_eq]; ring

/-- First-order $O(\epsilon)$ solvability condition for positive critical defect ($U^+$) at any
lattice site $n \ne 0$ with $\eta = \epsilon n$. -/
theorem first_order_solvability_plus {γ ε E₁ : ℝ} {f f' : ℝ → ℝ} {n : ℤ} (hε : 0 < ε)
    (hn : n ≠ 0) :
    -Real.exp (-γ) * (f' (ε * n) * modifiedStandingModePlus γ (n - 1)) +
        Real.exp γ * (f' (ε * n) * modifiedStandingModePlus γ (n + 1)) =
      E₁ * (f (ε * n) * modifiedStandingModePlus γ n) ↔
      2 * Real.sinh γ * f' (ε * n) = -E₁ * realSign (ε * n) * f (ε * n) := by
  rcases lt_or_gt_of_ne hn with hn_neg | hn_pos
  · have hη_neg : ε * (n : ℝ) < 0 := mul_neg_of_pos_of_neg hε (Int.cast_lt_zero.mpr hn_neg)
    rw [modifiedStandingModePlus_of_nonpos γ (le_of_lt hn_neg),
      modifiedStandingModePlus_of_nonpos γ (by omega),
      modifiedStandingModePlus_of_nonpos γ (by omega), realSign_of_neg hη_neg, two_mul_sinh]
    constructor <;> intro h <;> linarith
  · have hη_pos : 0 < ε * (n : ℝ) := mul_pos hε (Int.cast_pos.mpr hn_pos)
    have hu_ne : (Real.exp (-2 * γ)) ^ n ≠ 0 := zpow_ne_zero n (Real.exp_ne_zero _)
    rw [modifiedStandingModePlus_of_pos γ hn_pos, modifiedStandingModePlus_of_nonneg γ (by omega),
      modifiedStandingModePlus_of_pos γ (by omega), exp_neg_two_mul_zpow_sub_one,
      exp_neg_two_mul_zpow_add_one, realSign_of_pos hη_pos, skew_hop_combo]
    have hrhs :
        E₁ * (f (ε * n) * Real.exp (-2 * γ) ^ n) = (E₁ * f (ε * n)) * Real.exp (-2 * γ) ^ n := by
      ring
    rw [hrhs, mul_eq_mul_right_iff]; simp only [hu_ne, or_false]
    constructor <;> intro h <;> linarith

/-- First-order $O(\epsilon)$ solvability condition for negative critical defect ($U^-$) at any
lattice site $n \ne 0$ with $\eta = \epsilon n$. -/
theorem first_order_solvability_minus {γ ε E₁ : ℝ} {f f' : ℝ → ℝ} {n : ℤ} (hε : 0 < ε)
    (hn : n ≠ 0) :
    -Real.exp (-γ) * (f' (ε * n) * modifiedStandingModeMinus γ (n - 1)) +
        Real.exp γ * (f' (ε * n) * modifiedStandingModeMinus γ (n + 1)) =
      E₁ * (f (ε * n) * modifiedStandingModeMinus γ n) ↔
      2 * Real.sinh γ * f' (ε * n) = E₁ * realSign (ε * n) * f (ε * n) := by
  rcases lt_or_gt_of_ne hn with hn_neg | hn_pos
  · have hη_neg : ε * (n : ℝ) < 0 := mul_neg_of_pos_of_neg hε (Int.cast_lt_zero.mpr hn_neg)
    have hu_ne : (-1 : ℝ) ^ n ≠ 0 := zpow_ne_zero n (by norm_num)
    rw [modifiedStandingModeMinus_of_nonpos γ (le_of_lt hn_neg),
      modifiedStandingModeMinus_of_nonpos γ (by omega),
      modifiedStandingModeMinus_of_nonpos γ (by omega),
      neg_one_zpow_sub_one, neg_one_zpow_add_one, realSign_of_neg hη_neg, two_mul_sinh]
    have hlhs :
        -Real.exp (-γ) * (f' (ε * n) * -(-1 : ℝ) ^ n) +
            Real.exp γ * (f' (ε * n) * -(-1 : ℝ) ^ n) =
          (-(Real.exp γ - Real.exp (-γ)) * f' (ε * n)) * (-1 : ℝ) ^ n := by ring
    have hrhs : E₁ * (f (ε * n) * (-1 : ℝ) ^ n) = (E₁ * f (ε * n)) * (-1 : ℝ) ^ n := by ring
    rw [hlhs, hrhs, mul_eq_mul_right_iff]; simp only [hu_ne, or_false]
    constructor <;> intro h <;> linarith
  · have hη_pos : 0 < ε * (n : ℝ) := mul_pos hε (Int.cast_pos.mpr hn_pos)
    have hu_ne : (-Real.exp (-2 * γ)) ^ n ≠ 0 :=
      zpow_ne_zero n (neg_ne_zero.mpr (Real.exp_ne_zero _))
    rw [modifiedStandingModeMinus_of_pos γ hn_pos, modifiedStandingModeMinus_of_nonneg γ (by omega),
      modifiedStandingModeMinus_of_pos γ (by omega), neg_exp_neg_two_mul_zpow_sub_one,
      neg_exp_neg_two_mul_zpow_add_one, realSign_of_pos hη_pos]
    have hlhs :
        -Real.exp (-γ) * (f' (ε * n) * (-Real.exp (2 * γ) * (-Real.exp (-2 * γ)) ^ n)) +
            Real.exp γ * (f' (ε * n) * (-Real.exp (-2 * γ) * (-Real.exp (-2 * γ)) ^ n)) =
          (2 * Real.sinh γ * f' (ε * n)) * (-Real.exp (-2 * γ)) ^ n := by
      linarith [skew_hop_combo γ (f' (ε * n)) ((-Real.exp (-2 * γ)) ^ n)]
    have hrhs :
        E₁ * (f (ε * n) * (-Real.exp (-2 * γ)) ^ n) = (E₁ * f (ε * n)) * (-Real.exp (-2 * γ)) ^ n :=
      by ring
    rw [hlhs, hrhs, mul_eq_mul_right_iff]; simp only [hu_ne, or_false]
    constructor <;> intro h <;> linarith

/-- Second-order $O(\epsilon^2)$ operator reduction for $U^+$ at any site $n \ne 0$. -/
theorem second_order_operator_plus (γ : ℝ) (f'' : ℝ → ℝ) (η : ℝ) {n : ℤ} (hn : n ≠ 0) :
    (1 / 2 : ℝ) * Real.exp (-γ) * (f'' η * modifiedStandingModePlus γ (n - 1)) +
        (1 / 2 : ℝ) * Real.exp γ * (f'' η * modifiedStandingModePlus γ (n + 1)) =
      Real.cosh γ * f'' η * modifiedStandingModePlus γ n := by
  rcases lt_or_gt_of_ne hn with hn_neg | hn_pos
  · rw [modifiedStandingModePlus_of_nonpos γ (le_of_lt hn_neg),
      modifiedStandingModePlus_of_nonpos γ (by omega),
      modifiedStandingModePlus_of_nonpos γ (by omega), Real.cosh_eq]; ring
  · rw [modifiedStandingModePlus_of_pos γ hn_pos, modifiedStandingModePlus_of_nonneg γ (by omega),
      modifiedStandingModePlus_of_pos γ (by omega), exp_neg_two_mul_zpow_sub_one,
      exp_neg_two_mul_zpow_add_one, sym_hop_combo]

/-- Second-order $O(\epsilon^2)$ operator reduction for $U^-$ at any site $n \ne 0$. -/
theorem second_order_operator_minus (γ : ℝ) (f'' : ℝ → ℝ) (η : ℝ) {n : ℤ} (hn : n ≠ 0) :
    (1 / 2 : ℝ) * Real.exp (-γ) * (f'' η * modifiedStandingModeMinus γ (n - 1)) +
        (1 / 2 : ℝ) * Real.exp γ * (f'' η * modifiedStandingModeMinus γ (n + 1)) =
      -Real.cosh γ * f'' η * modifiedStandingModeMinus γ n := by
  rcases lt_or_gt_of_ne hn with hn_neg | hn_pos
  · rw [modifiedStandingModeMinus_of_nonpos γ (le_of_lt hn_neg),
      modifiedStandingModeMinus_of_nonpos γ (by omega),
      modifiedStandingModeMinus_of_nonpos γ (by omega),
      neg_one_zpow_sub_one, neg_one_zpow_add_one, Real.cosh_eq]; ring
  · rw [modifiedStandingModeMinus_of_pos γ hn_pos, modifiedStandingModeMinus_of_nonneg γ (by omega),
      modifiedStandingModeMinus_of_pos γ (by omega), neg_exp_neg_two_mul_zpow_sub_one,
      neg_exp_neg_two_mul_zpow_add_one]
    linarith [sym_hop_combo γ (f'' η) ((-Real.exp (-2 * γ)) ^ n)]

/-! ### Effective $\delta$-Potential Schrödinger Equation, Dichotomy, and Fourier Transform -/

/-- For $\eta \ge 0$, $f(\eta) = \exp\bigl(-\frac{\alpha}{2\cosh\gamma}\eta\bigr)$. -/
theorem effectiveEnvelope_eq_exp_neg {γ α η : ℝ} (hη : 0 ≤ η) :
    effectiveEnvelope γ α η = Real.exp (-(α / (2 * Real.cosh γ)) * η) := by
  rw [effectiveEnvelope_apply, abs_of_nonneg hη]

/-- For $\eta \le 0$, $f(\eta) = \exp\bigl(\frac{\alpha}{2\cosh\gamma}\eta\bigr)$. -/
theorem effectiveEnvelope_eq_exp_pos {γ α η : ℝ} (hη : η ≤ 0) :
    effectiveEnvelope γ α η = Real.exp ((α / (2 * Real.cosh γ)) * η) := by
  rw [effectiveEnvelope_apply, abs_of_nonpos hη]; ring_nf

private lemma effectiveEnvelope_sq_eq_exp_pos {γ α η : ℝ} (hη : η ≤ 0) :
    (effectiveEnvelope γ α η) ^ 2 = Real.exp ((α / Real.cosh γ) * η) := by
  rw [effectiveEnvelope_eq_exp_pos hη, ← Real.exp_nat_mul]; congr 1; ring

private lemma effectiveEnvelope_sq_eq_exp_neg {γ α η : ℝ} (hη : 0 ≤ η) :
    (effectiveEnvelope γ α η) ^ 2 = Real.exp (-(α / Real.cosh γ) * η) := by
  rw [effectiveEnvelope_eq_exp_neg hη, ← Real.exp_nat_mul]; congr 1; ring

/-- Derivative of `effectiveEnvelope γ α` at $\eta > 0$. -/
theorem hasDerivAt_effectiveEnvelope_of_pos {γ α η : ℝ} (hη : 0 < η) :
    HasDerivAt (effectiveEnvelope γ α) (-(α / (2 * Real.cosh γ)) * effectiveEnvelope γ α η) η := by
  have hlin : HasDerivAt (fun x : ℝ ↦ -(α / (2 * Real.cosh γ)) * x)
      (-(α / (2 * Real.cosh γ))) η := by
    simpa using (hasDerivAt_id η).const_mul (-(α / (2 * Real.cosh γ)))
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-(α / (2 * Real.cosh γ)) * x))
      (Real.exp (-(α / (2 * Real.cosh γ)) * η) * (-(α / (2 * Real.cosh γ)))) η :=
    (Real.hasDerivAt_exp _).comp η hlin
  have heq : effectiveEnvelope γ α =ᶠ[nhds η]
      fun x : ℝ ↦ Real.exp (-(α / (2 * Real.cosh γ)) * x) := by
    filter_upwards [eventually_gt_nhds hη] with x hx
    exact effectiveEnvelope_eq_exp_neg (le_of_lt hx)
  rw [effectiveEnvelope_eq_exp_neg (le_of_lt hη), mul_comm]
  exact hexp.congr_of_eventuallyEq heq

/-- Derivative of `effectiveEnvelope γ α` at $\eta < 0$. -/
theorem hasDerivAt_effectiveEnvelope_of_neg {γ α η : ℝ} (hη : η < 0) :
    HasDerivAt (effectiveEnvelope γ α) ((α / (2 * Real.cosh γ)) * effectiveEnvelope γ α η) η := by
  have hlin : HasDerivAt (fun x : ℝ ↦ (α / (2 * Real.cosh γ)) * x) (α / (2 * Real.cosh γ)) η := by
    simpa using (hasDerivAt_id η).const_mul (α / (2 * Real.cosh γ))
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp ((α / (2 * Real.cosh γ)) * x))
      (Real.exp ((α / (2 * Real.cosh γ)) * η) * (α / (2 * Real.cosh γ))) η :=
    (Real.hasDerivAt_exp _).comp η hlin
  have heq : effectiveEnvelope γ α =ᶠ[nhds η]
      fun x : ℝ ↦ Real.exp ((α / (2 * Real.cosh γ)) * x) := by
    filter_upwards [eventually_lt_nhds hη] with x hx
    exact effectiveEnvelope_eq_exp_pos (le_of_lt hx)
  rw [effectiveEnvelope_eq_exp_pos (le_of_lt hη), mul_comm]
  exact hexp.congr_of_eventuallyEq heq

/-- Pointwise derivative of `effectiveEnvelope γ α` away from $\eta = 0$. -/
theorem deriv_effectiveEnvelope_of_ne {γ α η : ℝ} (hη : η ≠ 0) :
    deriv (effectiveEnvelope γ α) η =
      -(α / (2 * Real.cosh γ)) * realSign η * effectiveEnvelope γ α η := by
  rcases lt_or_gt_of_ne hη with hneg | hpos
  · rw [(hasDerivAt_effectiveEnvelope_of_neg hneg).deriv, realSign_of_neg hneg]; ring
  · rw [(hasDerivAt_effectiveEnvelope_of_pos hpos).deriv, realSign_of_pos hpos]; ring

private lemma ae_ne_zero : ∀ᵐ η : ℝ ∂MeasureTheory.volume, η ≠ 0 := by
  rw [MeasureTheory.ae_iff]
  have hset : {a : ℝ | ¬a ≠ 0} = {0} := by ext a; simp
  rw [hset]; exact MeasureTheory.measure_singleton 0

/-- Weak distributional solution identity for the effective $\delta$-potential Schrödinger equation
$\cosh\gamma\, f''(\eta) + \alpha\delta(\eta)f(\eta) = \frac{\alpha^2}{4\cosh\gamma} f(\eta)$
against every compactly supported $C^1$ test function $\varphi \in C^1_c(\mathbb{R})$. -/
theorem effectiveSchrodinger_weak_solution (γ α : ℝ) (φ : ℝ → ℝ) (hφ_c1 : ContDiff ℝ 1 φ)
    (hφ_supp : HasCompactSupport φ) :
    -Real.cosh γ * (∫ η : ℝ, deriv (effectiveEnvelope γ α) η * deriv φ η) +
        α * effectiveEnvelope γ α 0 * φ 0 =
      (α ^ 2 / (4 * Real.cosh γ)) * ∫ η : ℝ, effectiveEnvelope γ α η * φ η := by
  set β : ℝ := α / (2 * Real.cosh γ)
  obtain ⟨R₀, hR₀⟩ := hφ_supp.isCompact.isBounded.subset_ball 0
  set R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hsupp_sub : tsupport φ ⊆ Set.Ioo (-R) R := fun x hx ↦ by
    have hball : x ∈ Metric.ball (0 : ℝ) R₀ := hR₀ hx
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hball
    exact ⟨lt_of_le_of_lt (neg_le_neg (le_max_left R₀ 1)) hball.1,
      lt_of_lt_of_le hball.2 (le_max_left R₀ 1)⟩
  have hφ_negR : φ (-R) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ lt_irrefl (-R) (hsupp_sub h).1
  have hφ_posR : φ R = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ lt_irrefl R (hsupp_sub h).2
  have hφ_diff : ∀ x : ℝ, HasDerivAt φ (deriv φ x) x :=
    fun x ↦ (hφ_c1.differentiable one_ne_zero x).hasDerivAt
  have hφ_cont : Continuous φ := hφ_c1.continuous
  have hφ'_cont : Continuous (deriv φ) := (contDiff_one_iff_deriv.mp hφ_c1).2
  have hfφ_cont : Continuous (fun η ↦ effectiveEnvelope γ α η * φ η) :=
    (by rw [effectiveEnvelope_def]; fun_prop : Continuous (effectiveEnvelope γ α)).mul hφ_cont
  have h_eq_int₁ :
      ∫ η : ℝ, deriv (effectiveEnvelope γ α) η * deriv φ η =
        ∫ η in (-R)..R, deriv (effectiveEnvelope γ α) η * deriv φ η := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun η hη ↦ ?_).symm
    have hnot : η ∉ tsupport φ := fun hmem ↦ hη (Set.Ioo_subset_Ioc_self (hsupp_sub hmem))
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ hnot (tsupport_deriv_subset h), mul_zero]
  have h_eq_int₂ :
      ∫ η : ℝ, effectiveEnvelope γ α η * φ η =
        ∫ η in (-R)..R, effectiveEnvelope γ α η * φ η := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun η hη ↦ ?_).symm
    rw [image_eq_zero_of_notMem_tsupport
      fun hmem ↦ hη (Set.Ioo_subset_Ioc_self (hsupp_sub hmem)), mul_zero]
  let u₁ : ℝ → ℝ := fun η ↦ β * Real.exp (β * η)
  let u₁' : ℝ → ℝ := fun η ↦ β ^ 2 * Real.exp (β * η)
  let u₂ : ℝ → ℝ := fun η ↦ -β * Real.exp (-β * η)
  let u₂' : ℝ → ℝ := fun η ↦ β ^ 2 * Real.exp (-β * η)
  have hu₁_deriv : ∀ x : ℝ, HasDerivAt u₁ (u₁' x) x := fun x ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ β * t) β x := by
      simpa using (hasDerivAt_id x).const_mul β
    simpa [u₁, u₁', mul_assoc, mul_comm, sq] using ((Real.hasDerivAt_exp _).comp x hlin).const_mul β
  have hu₂_deriv : ∀ x : ℝ, HasDerivAt u₂ (u₂' x) x := fun x ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ -β * t) (-β) x := by
      simpa using (hasDerivAt_id x).const_mul (-β)
    simpa [u₂, u₂', mul_assoc, mul_comm, sq] using
      ((Real.hasDerivAt_exp _).comp x hlin).const_mul (-β)
  have hibp₁ := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ ↦ hu₁_deriv x) (fun x _ ↦ hφ_diff x)
    ((by dsimp [u₁']; fun_prop : Continuous u₁').intervalIntegrable (-R) 0)
    (hφ'_cont.intervalIntegrable (-R) 0)
  have hibp₂ := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ ↦ hu₂_deriv x) (fun x _ ↦ hφ_diff x)
    ((by dsimp [u₂']; fun_prop : Continuous u₂').intervalIntegrable 0 R)
    (hφ'_cont.intervalIntegrable 0 R)
  have hae_left : ∀ᵐ η : ℝ ∂MeasureTheory.volume, η ∈ Set.uIoc (-R) 0 →
      deriv (effectiveEnvelope γ α) η * deriv φ η = u₁ η * deriv φ η := by
    filter_upwards [ae_ne_zero] with η hne hmem
    rw [Set.uIoc_of_le (by linarith)] at hmem
    rw [deriv_effectiveEnvelope_of_ne hne, realSign_of_neg (lt_of_le_of_ne hmem.2 hne),
      effectiveEnvelope_eq_exp_pos hmem.2]
    dsimp [u₁, β]; ring
  have hae_right : ∀ᵐ η : ℝ ∂MeasureTheory.volume, η ∈ Set.uIoc 0 R →
      deriv (effectiveEnvelope γ α) η * deriv φ η = u₂ η * deriv φ η :=
    Filter.Eventually.of_forall fun η hmem ↦ by
      rw [Set.uIoc_of_le (le_of_lt hR_pos)] at hmem
      rw [deriv_effectiveEnvelope_of_ne (ne_of_gt hmem.1), realSign_of_pos hmem.1,
        effectiveEnvelope_eq_exp_neg (le_of_lt hmem.1)]
      dsimp [u₂, β]; ring
  have hint_left := (((by dsimp [u₁]; fun_prop : Continuous u₁).mul hφ'_cont).intervalIntegrable
    (-R) 0).congr_ae ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr
      (hae_left.mono fun _ h hmem ↦ (h hmem).symm))
  have hint_right := (((by dsimp [u₂]; fun_prop : Continuous u₂).mul hφ'_cont).intervalIntegrable
    0 R).congr_ae ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr
      (hae_right.mono fun _ h hmem ↦ (h hmem).symm))
  have hleft_rhs :
      ∫ η in (-R)..0, u₁' η * φ η = β ^ 2 * ∫ η in (-R)..0, effectiveEnvelope γ α η * φ η := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun η hmem ↦ ?_)
    rw [Set.uIoc_of_le (by linarith)] at hmem
    rw [effectiveEnvelope_eq_exp_pos hmem.2]; dsimp [u₁', β]; ring
  have hright_rhs :
      ∫ η in 0..R, u₂' η * φ η = β ^ 2 * ∫ η in 0..R, effectiveEnvelope γ α η * φ η := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun η hmem ↦ ?_)
    rw [Set.uIoc_of_le (le_of_lt hR_pos)] at hmem
    rw [effectiveEnvelope_eq_exp_neg (le_of_lt hmem.1)]; dsimp [u₂', β]; ring
  have hsplit₂ :
      (∫ η in (-R)..0, effectiveEnvelope γ α η * φ η) +
          (∫ η in 0..R, effectiveEnvelope γ α η * φ η) =
        ∫ η in (-R)..R, effectiveEnvelope γ α η * φ η :=
    intervalIntegral.integral_add_adjacent_intervals
      (hfφ_cont.intervalIntegrable (-R) 0) (hfφ_cont.intervalIntegrable 0 R)
  have htotal :
      ∫ η : ℝ, deriv (effectiveEnvelope γ α) η * deriv φ η =
        2 * β * φ 0 - β ^ 2 * ∫ η : ℝ, effectiveEnvelope γ α η * φ η := by
    rw [h_eq_int₁, ← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right,
      intervalIntegral.integral_congr_ae hae_left, intervalIntegral.integral_congr_ae hae_right,
      hibp₁, hibp₂, hleft_rhs, hright_rhs, h_eq_int₂, hφ_negR, hφ_posR]
    calc
      (u₁ 0 * φ 0 - u₁ (-R) * 0 - β ^ 2 * ∫ η in (-R)..0, effectiveEnvelope γ α η * φ η) +
          (u₂ R * 0 - u₂ 0 * φ 0 - β ^ 2 * ∫ η in 0..R, effectiveEnvelope γ α η * φ η)
        = (u₁ 0 - u₂ 0) * φ 0 -
            β ^ 2 * ((∫ η in (-R)..0, effectiveEnvelope γ α η * φ η) +
              (∫ η in 0..R, effectiveEnvelope γ α η * φ η)) := by ring
      _ = 2 * β * φ 0 - β ^ 2 * ∫ η in (-R)..R, effectiveEnvelope γ α η * φ η := by
          rw [hsplit₂]; simp only [u₁, u₂, mul_zero, Real.exp_zero, mul_one]; ring
  have hc_ne : Real.cosh γ ≠ 0 := (Real.cosh_pos γ).ne'
  rw [htotal, effectiveEnvelope_zero]; dsimp [β]; field_simp [hc_ne]; ring

private lemma one_le_effectiveEnvelope_of_nonpos {γ α : ℝ} (hα : α ≤ 0) (η : ℝ) :
    (1 : ℝ) ≤ effectiveEnvelope γ α η := by
  have h2c_pos : 0 < 2 * Real.cosh γ := by linarith [Real.cosh_pos γ]
  rw [effectiveEnvelope_apply]
  exact Real.one_le_exp (mul_nonneg (neg_nonneg.mpr
    (div_nonpos_of_nonpos_of_nonneg hα (le_of_lt h2c_pos))) (abs_nonneg η))

/-- The effective envelope $f(\eta)$ decays to $0$ as $\lvert\eta\rvert \to \infty$ if and only
if $\alpha > 0$. -/
theorem effectiveEnvelope_tendsto_zero_iff {γ α : ℝ} :
    Filter.Tendsto (effectiveEnvelope γ α) (Filter.cocompact ℝ) (nhds 0) ↔ 0 < α := by
  have h2c_pos : 0 < 2 * Real.cosh γ := by linarith [Real.cosh_pos γ]
  constructor
  · intro htend; by_contra hα; push Not at hα
    linarith [le_of_tendsto_of_tendsto tendsto_const_nhds htend
      (Filter.Eventually.of_forall (one_le_effectiveEnvelope_of_nonpos hα))]
  · intro hα
    have hnorm : Filter.Tendsto (fun η : ℝ ↦ |η|) (Filter.cocompact ℝ) Filter.atTop := by
      rw [Filter.tendsto_atTop]; intro b
      filter_upwards [Filter.mem_cocompact.mpr ⟨Metric.closedBall (0 : ℝ) (max b 0),
        isCompact_closedBall _ _, Set.Subset.refl _⟩] with η hη
      simp only [Set.mem_compl_iff, Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le] at hη
      exact le_trans (le_max_left b 0) (le_of_lt hη)
    rw [effectiveEnvelope_def]
    exact Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (div_pos hα h2c_pos)) hnorm)

/-- The effective envelope $f(\eta)$ belongs to $L^2(\mathbb{R})$ if and only if $\alpha > 0$. -/
theorem effectiveEnvelope_integrable_sq_iff {γ α : ℝ} :
    MeasureTheory.Integrable (fun η ↦ (effectiveEnvelope γ α η) ^ 2) ↔ 0 < α := by
  constructor
  · intro hint; by_contra hα; push Not at hα
    have hge : ∀ η : ℝ, ‖(1 : ℝ)‖ ≤ (effectiveEnvelope γ α η) ^ 2 := fun η ↦ by
      rw [Real.norm_eq_abs, abs_one]
      nlinarith [one_le_effectiveEnvelope_of_nonpos hα (γ := γ) η]
    have hconst : MeasureTheory.Integrable (fun _ : ℝ ↦ (1 : ℝ)) :=
      hint.mono' MeasureTheory.aestronglyMeasurable_const (Filter.Eventually.of_forall hge)
    have hfin :=
      (MeasureTheory.integrable_const_iff_isFiniteMeasure (one_ne_zero : (1 : ℝ) ≠ 0)).mp hconst
    exact absurd hfin.measure_univ_lt_top (by simp)
  · intro hα
    have hc_pos : 0 < α / Real.cosh γ := div_pos hα (Real.cosh_pos γ)
    have hleft := (integrableOn_exp_mul_Iic hc_pos 0).congr_fun
      (fun _ hη ↦ (effectiveEnvelope_sq_eq_exp_pos hη).symm) measurableSet_Iic
    have hright := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc_pos) 0).congr_fun
      (fun _ hη ↦ (effectiveEnvelope_sq_eq_exp_neg (le_of_lt hη)).symm) measurableSet_Ioi
    rw [← MeasureTheory.integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact hleft.union hright

/-- Exact $L^2(\mathbb{R})$ norm squared $\int_{-\infty}^{\infty} f(\eta)^2\,d\eta =
\frac{2\cosh\gamma}{\alpha}$ for $\alpha > 0$. -/
theorem integral_effectiveEnvelope_sq {γ α : ℝ} (hα : 0 < α) :
    ∫ η : ℝ, (effectiveEnvelope γ α η) ^ 2 = (2 * Real.cosh γ) / α := by
  have hc_pos : 0 < α / Real.cosh γ := div_pos hα (Real.cosh_pos γ)
  have hc_ne : α / Real.cosh γ ≠ 0 := ne_of_gt hc_pos
  have hcos_ne : Real.cosh γ ≠ 0 := (Real.cosh_pos γ).ne'
  have hint_sq := (effectiveEnvelope_integrable_sq_iff (γ := γ)).mpr hα
  rw [← intervalIntegral.integral_Iic_add_Ioi hint_sq.integrableOn hint_sq.integrableOn (b := 0),
    MeasureTheory.setIntegral_congr_fun measurableSet_Iic
      (fun _ hη ↦ effectiveEnvelope_sq_eq_exp_pos hη),
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
      (fun _ hη ↦ effectiveEnvelope_sq_eq_exp_neg (le_of_lt hη)),
    integral_exp_mul_Iic hc_pos 0, integral_exp_mul_Ioi (neg_lt_zero.mpr hc_pos) 0]
  simp only [mul_zero, Real.exp_zero]; field_simp [hc_ne, hcos_ne]; ring

/-- Quadratic energy identity for the decaying envelope ($\alpha > 0$):
$-\cosh\gamma \int_{-\infty}^\infty f'(\eta)^2\,d\eta + \alpha f(0)^2 =
\frac{\alpha^2}{4\cosh\gamma} \int_{-\infty}^\infty f(\eta)^2\,d\eta$. -/
theorem effectiveEnvelope_energy_identity {γ α : ℝ} (hα : 0 < α) :
    -Real.cosh γ * (∫ η : ℝ, (deriv (effectiveEnvelope γ α) η) ^ 2) +
        α * (effectiveEnvelope γ α 0) ^ 2 =
      (α ^ 2 / (4 * Real.cosh γ)) * ∫ η : ℝ, (effectiveEnvelope γ α η) ^ 2 := by
  have hae : (fun η ↦ (deriv (effectiveEnvelope γ α) η) ^ 2) =ᵐ[MeasureTheory.volume]
      fun η ↦ (α / (2 * Real.cosh γ)) ^ 2 * (effectiveEnvelope γ α η) ^ 2 := by
    filter_upwards [ae_ne_zero] with η hη
    rw [deriv_effectiveEnvelope_of_ne hη]
    rcases lt_or_gt_of_ne hη with hneg | hpos
    · rw [realSign_of_neg hneg]; ring
    · rw [realSign_of_pos hpos]; ring
  rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_const_mul,
    integral_effectiveEnvelope_sq hα, effectiveEnvelope_zero]
  have hc_ne : Real.cosh γ ≠ 0 := (Real.cosh_pos γ).ne'
  have hα_ne : α ≠ 0 := ne_of_gt hα
  field_simp [hc_ne, hα_ne]; ring

/-- Sign criterion from the integrated Schrödinger energy identity: any non-trivial $L^2$ state
satisfying the integrated energy identity with $\lambda > 0$ forces $\alpha > 0$. -/
theorem effectiveSchrodinger_energy_implies_alpha_pos {γ α lam : ℝ} (hlam : 0 < lam)
    (f : ℝ → ℝ) (hf_ne : ∫ η : ℝ, f η ^ 2 ≠ 0)
    (henergy : -Real.cosh γ * (∫ η : ℝ, (deriv f η) ^ 2) + α * f 0 ^ 2 =
      lam * ∫ η : ℝ, f η ^ 2) :
    0 < α := by
  have h_sq_pos : 0 < ∫ η : ℝ, f η ^ 2 :=
    lt_of_le_of_ne (MeasureTheory.integral_nonneg fun η ↦ sq_nonneg (f η)) hf_ne.symm
  have h_rhs_pos : 0 < lam * ∫ η : ℝ, f η ^ 2 := mul_pos hlam h_sq_pos
  have h_kin_nonneg : 0 ≤ Real.cosh γ * ∫ η : ℝ, (deriv f η) ^ 2 :=
    mul_nonneg (le_of_lt (Real.cosh_pos γ)) (MeasureTheory.integral_nonneg fun η ↦ sq_nonneg _)
  exact pos_of_mul_pos_left (by linarith : 0 < α * f 0 ^ 2) (sq_nonneg (f 0))

/-- Fourier transform of the effective envelope $f(\eta) = \exp\bigl(-\frac{\alpha}{2\cosh\gamma}
\lvert\eta\rvert\bigr)$ for $\alpha > 0$:
$\int_{-\infty}^{\infty} f(\eta) e^{-i\xi\eta}\,d\eta =
\frac{\alpha}{\frac{\alpha^2}{4\cosh\gamma} + \cosh\gamma\,\xi^2}$. -/
theorem effectiveEnvelope_fourierTransform {γ α ξ : ℝ} (hα : 0 < α) :
    ∫ η : ℝ, (effectiveEnvelope γ α η : ℂ) * Complex.exp (-Complex.I * ξ * η) =
      (α : ℂ) / ((α ^ 2 / (4 * Real.cosh γ) : ℂ) + (Real.cosh γ : ℂ) * (ξ : ℂ) ^ 2) := by
  set β : ℝ := α / (2 * Real.cosh γ)
  have hβ_pos : 0 < β := div_pos hα (by linarith [Real.cosh_pos γ])
  set z₁ : ℂ := (β : ℂ) - Complex.I * (ξ : ℂ)
  set z₂ : ℂ := -(β : ℂ) - Complex.I * (ξ : ℂ)
  have hz₁_re : 0 < z₁.re := by simp [z₁, hβ_pos]
  have hz₂_re : z₂.re < 0 := by simp [z₂, hβ_pos]
  have hleft_eq : ∀ η : ℝ, η ≤ 0 →
      (effectiveEnvelope γ α η : ℂ) * Complex.exp (-Complex.I * ξ * η) =
        Complex.exp (z₁ * η) := fun η hη ↦ by
    rw [effectiveEnvelope_eq_exp_pos hη, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; dsimp [z₁]; simp only [Complex.ofReal_mul]; ring
  have hright_eq : ∀ η : ℝ, 0 < η →
      (effectiveEnvelope γ α η : ℂ) * Complex.exp (-Complex.I * ξ * η) =
        Complex.exp (z₂ * η) := fun η hη ↦ by
    rw [effectiveEnvelope_eq_exp_neg (le_of_lt hη), Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; dsimp [z₂]; simp only [Complex.ofReal_mul, Complex.ofReal_neg]; ring
  rw [← intervalIntegral.integral_Iic_add_Ioi
      ((integrableOn_exp_mul_complex_Iic hz₁_re 0).congr_fun
        (fun η hη ↦ (hleft_eq η hη).symm) measurableSet_Iic)
      ((integrableOn_exp_mul_complex_Ioi hz₂_re 0).congr_fun
        (fun η hη ↦ (hright_eq η hη).symm) measurableSet_Ioi) (b := 0),
    MeasureTheory.setIntegral_congr_fun measurableSet_Iic hleft_eq,
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hright_eq,
    integral_exp_mul_complex_Iic hz₁_re 0, integral_exp_mul_complex_Ioi hz₂_re 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hz₁_ne : z₁ ≠ 0 := fun h ↦ by simp [h] at hz₁_re
  have hz₂_ne : z₂ ≠ 0 := fun h ↦ by simp [h] at hz₂_re
  have hc_ne : (Real.cosh γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos γ).ne'
  have hden_ne :
      ((α ^ 2 / (4 * Real.cosh γ) : ℂ) + (Real.cosh γ : ℂ) * (ξ : ℂ) ^ 2) ≠ 0 := by
    have hcast :
        ((α ^ 2 / (4 * Real.cosh γ) : ℂ) + (Real.cosh γ : ℂ) * (ξ : ℂ) ^ 2) =
          ((α ^ 2 / (4 * Real.cosh γ) + Real.cosh γ * ξ ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.ofReal_ne_zero]
    have h1 : 0 < α ^ 2 / (4 * Real.cosh γ) :=
      div_pos (sq_pos_of_pos hα) (by linarith [Real.cosh_pos γ])
    linarith [mul_nonneg (le_of_lt (Real.cosh_pos γ)) (sq_nonneg ξ)]
  have hβ_cast : (β : ℂ) = (α : ℂ) / (2 * (Real.cosh γ : ℂ)) := by simp [β]
  have hsum_z : 1 / z₁ + -1 / z₂ = (2 * (β : ℂ)) / ((β : ℂ) ^ 2 + (ξ : ℂ) ^ 2) := by
    have hsq_ne : (β : ℂ) ^ 2 + (ξ : ℂ) ^ 2 ≠ 0 := by
      have hcast : ((β : ℂ) ^ 2 + (ξ : ℂ) ^ 2) = ((β ^ 2 + ξ ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast, Complex.ofReal_ne_zero]
      linarith [sq_pos_of_pos hβ_pos, sq_nonneg ξ]
    dsimp [z₁, z₂] at hz₁_ne hz₂_ne ⊢
    field_simp [hz₁_ne, hz₂_ne, hsq_ne]; ring_nf; rw [Complex.I_sq]; ring
  rw [hsum_z, hβ_cast]; field_simp [hc_ne, hden_ne]; ring

private lemma deriv_effectiveEnvelope_cancel {γ α c η : ℝ} (hη : η ≠ 0)
    (hode : 2 * Real.sinh γ * deriv (effectiveEnvelope γ α) η =
      c * realSign η * effectiveEnvelope γ α η) :
    c = -α * Real.tanh γ := by
  rw [deriv_effectiveEnvelope_of_ne hη] at hode
  have hf_ne : effectiveEnvelope γ α η ≠ 0 := (effectiveEnvelope_pos γ α η).ne'
  have hsgn_ne : realSign η ≠ 0 := by
    rcases lt_or_gt_of_ne hη with hneg | hpos
    · rw [realSign_of_neg hneg]; norm_num
    · rw [realSign_of_pos hpos]; norm_num
  have hc_ne : Real.cosh γ ≠ 0 := (Real.cosh_pos γ).ne'
  have hcancel :
      (-α * (Real.sinh γ / Real.cosh γ)) * (realSign η * effectiveEnvelope γ α η) =
        c * (realSign η * effectiveEnvelope γ α η) := by
    calc
      (-α * (Real.sinh γ / Real.cosh γ)) * (realSign η * effectiveEnvelope γ α η)
        = 2 * Real.sinh γ * (-(α / (2 * Real.cosh γ)) * realSign η * effectiveEnvelope γ α η) := by
            field_simp [hc_ne]
      _ = c * realSign η * effectiveEnvelope γ α η := hode
      _ = c * (realSign η * effectiveEnvelope γ α η) := by ring
  rw [Real.tanh_eq_sinh_div_cosh]
  exact (mul_right_cancel₀ (mul_ne_zero hsgn_ne hf_ne) hcancel).symm

/-- Determining $E^{(1)} = \alpha\tanh\gamma$ for a positive defect at any $\eta \ne 0$. -/
theorem first_order_eigenvalue_from_envelope_plus {γ α E₁ η : ℝ} (hη : η ≠ 0)
    (hode : 2 * Real.sinh γ * deriv (effectiveEnvelope γ α) η =
      -E₁ * realSign η * effectiveEnvelope γ α η) :
    E₁ = α * Real.tanh γ := by
  linarith [deriv_effectiveEnvelope_cancel hη hode]

/-- Determining $E^{(1)} = -\alpha\tanh\gamma$ for a negative defect at any $\eta \ne 0$. -/
theorem first_order_eigenvalue_from_envelope_minus {γ α E₁ η : ℝ} (hη : η ≠ 0)
    (hode : 2 * Real.sinh γ * deriv (effectiveEnvelope γ α) η =
      E₁ * realSign η * effectiveEnvelope γ α η) :
    E₁ = -α * Real.tanh γ :=
  deriv_effectiveEnvelope_cancel hη hode

end

end Papers.arxiv_2403_12546
