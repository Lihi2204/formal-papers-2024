module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aryeh Kontorovich, Ariel Avital, "Sharp
   bounds on aggregate expert error", arXiv:2407.16642 (v4), https://arxiv.org/abs/2407.16642v4.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_16642.UpperBound
public import Papers.arxiv_2407_16642.LowerBound

/-!
# Tightness Regimes, Counterexamples, and Formula Discrepancy Verification

Formalizes the sharpness examples, tightness regimes, and counterexamples in Section 3 of
Kontorovich and Avital (`arXiv:2407.16642v4`, lines 661–675 and 724–805), together with the
counterexample for the missing factor of $2$ in `eq:fopt` (lines 324–340).

## Main declarations

- `Papers.arxiv_2407_16642.errorProb_one_expert_eq_min` and
  `Papers.arxiv_2407_16642.putative_min_upperBound_strictly_lt`: sharpness of the
  $\sqrt{\theta \bar{\theta}}$ factor in Theorem `thm:ub` (`alt2025.tex`, lines 661–675).
- `Papers.arxiv_2407_16642.errorProb_one_expert_half_prior`: looseness of Theorem `thm:ub` in
  the small-error single-expert regime (`alt2025.tex`, lines 727–731).
- `Papers.arxiv_2407_16642.asymmetric_l2_counterexample_errorProb`,
  `Papers.arxiv_2407_16642.asymmetric_l2_counterexample_putative_bound`, and
  `Papers.arxiv_2407_16642.asymmetric_l2_counterexample_violation`: disproof of replacing
  $\|\gamma\|_1$ by $\|\gamma\|_2$ in Theorem `thm:lb` (`alt2025.tex`, lines 732–774).
- `Papers.arxiv_2407_16642.symm_nontight_errorProb`,
  `Papers.arxiv_2407_16642.symm_nontight_lowerBound`, and
  `Papers.arxiv_2407_16642.symm_nontight_strict_gap`: non-tightness regime for Theorem
  `thm:lb-symm` (`alt2025.tex`, lines 776–805).
- `Papers.arxiv_2407_16642.literalFoptScore` and
  `Papers.arxiv_2407_16642.erratum_fopt_counterexample`: verification that the literal
  unscaled formula in `eq:fopt` (`alt2025.tex`, lines 324–340) misclassifies $x = (\mathrm{true})$
  when $n = 1$, $\theta = 1/5$, and $\psi_1 = \eta_1 = 3/4$.

## Source correspondence

- `alt2025.tex`, Section 1 (`eq:fopt`, lines 324–340) and Section 3 (lines 661–675, 724–805).
-/

public section

namespace Papers.arxiv_2407_16642

open scoped BigOperators
open MeasureTheory ProbabilityTheory

private lemma sum_fin_one_bool (f : (Fin 1 → Bool) → ℝ) :
    ∑ x : Fin 1 → Bool, f x = f ![false] + f ![true] := by
  let e : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
  rw [← Equiv.sum_comp e, Fintype.sum_bool]
  have h0 : e false = ![false] := by
    ext i; fin_cases i; rfl
  have h1 : e true = ![true] := by
    ext i; fin_cases i; rfl
  rw [h0, h1, add_comm]

private lemma sum_fin_two_bool (f : (Fin 2 → Bool) → ℝ) :
    ∑ x : Fin 2 → Bool, f x =
      f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
  let e : (Bool × (Fin 1 → Bool)) ≃ (Fin 2 → Bool) :=
    Fin.consEquiv (fun _ : Fin 2 ↦ Bool)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool,
    sum_fin_one_bool, sum_fin_one_bool]
  have h00 : e (false, ![false]) = ![false, false] := by
    ext i; fin_cases i <;> rfl
  have h01 : e (false, ![true]) = ![false, true] := by
    ext i; fin_cases i <;> rfl
  have h10 : e (true, ![false]) = ![true, false] := by
    ext i; fin_cases i <;> rfl
  have h11 : e (true, ![true]) = ![true, true] := by
    ext i; fin_cases i <;> rfl
  rw [h00, h01, h10, h11]
  ring

/-- Single-expert symmetric evaluation (`alt2025.tex`, lines 668–674): for $n = 1$,
$\theta \in (0, 1)$, and $\psi_0 = \eta_0 = \theta$, the optimal error probability equals
$\min\{\theta, \bar{\theta}\}$. -/
theorem errorProb_one_expert_eq_min {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    errorProb θ hθ0.le hθ1.le (fun _ : Fin 1 ↦ θ) (fun _ : Fin 1 ↦ θ)
        (fun _ ↦ hθ0.le) (fun _ ↦ hθ1.le) (fun _ ↦ hθ0.le) (fun _ ↦ hθ1.le)
        (bayesOptimalRule θ (fun _ : Fin 1 ↦ θ) (fun _ : Fin 1 ↦ θ)) =
      min θ (compProb θ) := by
  rw [errorProb_bayesOptimalRule hθ0 hθ1 (fun _ ↦ hθ0) (fun _ ↦ hθ1) (fun _ ↦ hθ0) (fun _ ↦ hθ1),
    l1MinOverlap_apply, sum_fin_one_bool, add_comm]
  have htrue :
      min
        (θ * (prodBernoulliPMF (fun _ : Fin 1 ↦ θ) (fun _ ↦ hθ0.le) (fun _ ↦ hθ1.le)).toProbDist
          ![true])
        (compProb θ *
          (prodBernoulliPMF (fun _ : Fin 1 ↦ compProb θ)
            (fun _ ↦ (compProb_pos_iff.mpr hθ1).le)
            (fun _ ↦ (compProb_lt_one_iff.mpr hθ0).le)).toProbDist ![true]) =
      min (θ * θ) (compProb θ * compProb θ) := by
    rw [prodBernoulliPMF_toProbDist_apply, prodBernoulliPMF_toProbDist_apply,
      Fin.prod_univ_one, Fin.prod_univ_one]
    simp
  have hfalse :
      min
        (θ * (prodBernoulliPMF (fun _ : Fin 1 ↦ θ) (fun _ ↦ hθ0.le) (fun _ ↦ hθ1.le)).toProbDist
          ![false])
        (compProb θ *
          (prodBernoulliPMF (fun _ : Fin 1 ↦ compProb θ)
            (fun _ ↦ (compProb_pos_iff.mpr hθ1).le)
            (fun _ ↦ (compProb_lt_one_iff.mpr hθ0).le)).toProbDist ![false]) =
      min (θ * compProb θ) (compProb θ * θ) := by
    rw [prodBernoulliPMF_toProbDist_apply, prodBernoulliPMF_toProbDist_apply,
      Fin.prod_univ_one, Fin.prod_univ_one]
    simp
  rw [htrue, hfalse, mul_comm (compProb θ) θ, min_self]
  rcases le_total θ (compProb θ) with hle | hge
  · have hsq : θ * θ ≤ compProb θ * compProb θ :=
      mul_self_le_mul_self hθ0.le hle
    rw [min_eq_left hle, min_eq_left hsq]
    simp only [compProb_apply]
    ring
  · have hsq : compProb θ * compProb θ ≤ θ * θ :=
      mul_self_le_mul_self (compProb_pos_iff.mpr hθ1).le hge
    rw [min_eq_right hge, min_eq_right hsq]
    simp only [compProb_apply]
    ring

/-- Non-improvability of $\sqrt{\theta \bar{\theta}}$ to $\min\{\theta, \bar{\theta}\}$ in
Theorem `thm:ub` (`alt2025.tex`, lines 661–675): for $n = 1$, $\theta \in (0, 1/2)$, and
$\psi_0 = \eta_0 = \theta$, replacing $\sqrt{\theta \bar{\theta}}$ by
$\min\{\theta, \bar{\theta}\}$ would yield $2 \theta \sqrt{\theta \bar{\theta}} < \theta =
\mathbb{P}(f^{\mathrm{OPT}}(X) \neq Y)$. -/
theorem putative_min_upperBound_strictly_lt {θ : ℝ} (hθ0 : 0 < θ) (hθhalf : θ < 1 / 2) :
    2 * min θ (compProb θ) * Real.sqrt (θ * compProb θ) <
      errorProb θ hθ0.le (by linarith) (fun _ : Fin 1 ↦ θ) (fun _ : Fin 1 ↦ θ)
        (fun _ ↦ hθ0.le) (fun _ ↦ by linarith) (fun _ ↦ hθ0.le) (fun _ ↦ by linarith)
        (bayesOptimalRule θ (fun _ : Fin 1 ↦ θ) (fun _ : Fin 1 ↦ θ)) := by
  have hθ1 : θ < 1 := by linarith
  rw [errorProb_one_expert_eq_min hθ0 hθ1]
  have hmin : min θ (compProb θ) = θ := by
    apply min_eq_left
    simp only [compProb_apply]
    linarith
  rw [hmin]
  have hprod_lt : θ * compProb θ < (1 / 2 : ℝ) ^ 2 := by
    simp only [compProb_apply]
    nlinarith
  have hsqrt_lt : Real.sqrt (θ * compProb θ) < 1 / 2 := by
    calc
      Real.sqrt (θ * compProb θ) < Real.sqrt ((1 / 2 : ℝ) ^ 2) :=
        Real.sqrt_lt_sqrt
          (mul_nonneg hθ0.le (compProb_pos_iff.mpr hθ1).le) hprod_lt
      _ = 1 / 2 := Real.sqrt_sq (by norm_num)
  nlinarith

/-- Loose regime for Theorem `thm:ub` (`alt2025.tex`, lines 727–731): for $n = 1$, $\theta = 1/2$,
and $p_0 = \varepsilon \in (0, 1/2)$, the exact error probability is $\varepsilon$, whereas Theorem
`thm:ub` yields $\sqrt{\varepsilon(1 - \varepsilon)} > \varepsilon$. -/
theorem errorProb_one_expert_half_prior {ε : ℝ} (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) :
    errorProb (1 / 2) (by norm_num) (by norm_num) (fun _ : Fin 1 ↦ ε) (fun _ : Fin 1 ↦ ε)
        (fun _ ↦ hε0.le) (fun _ ↦ by linarith) (fun _ ↦ hε0.le) (fun _ ↦ by linarith)
        (bayesOptimalRule (1 / 2) (fun _ : Fin 1 ↦ ε) (fun _ : Fin 1 ↦ ε)) = ε ∧
      ε < Real.sqrt (ε * compProb ε) := by
  have hε1 : ε < 1 := by linarith
  refine ⟨?_, ?_⟩
  · rw [errorProb_bayesOptimalRule_symm_half (fun _ ↦ hε0) (fun _ ↦ hε1),
      l1MinOverlap_apply, sum_fin_one_bool]
    have hf :
        min ((prodBernoulliPMF (fun _ : Fin 1 ↦ ε) (fun _ ↦ hε0.le) (fun _ ↦ hε1.le)).toProbDist
              ![false])
          ((prodBernoulliPMF (fun _ : Fin 1 ↦ compProb ε)
              (fun _ ↦ (compProb_pos_iff.mpr hε1).le)
              (fun _ ↦ (compProb_lt_one_iff.mpr hε0).le)).toProbDist ![false]) = ε := by
      rw [prodBernoulliPMF_toProbDist_apply, prodBernoulliPMF_toProbDist_apply,
        Fin.prod_univ_one, Fin.prod_univ_one]
      simp only [Matrix.cons_val_zero, Bool.false_eq_true, ↓reduceIte, compProb_compProb]
      apply min_eq_right
      simp only [compProb_apply]
      linarith
    have ht :
        min ((prodBernoulliPMF (fun _ : Fin 1 ↦ ε) (fun _ ↦ hε0.le) (fun _ ↦ hε1.le)).toProbDist
              ![true])
          ((prodBernoulliPMF (fun _ : Fin 1 ↦ compProb ε)
              (fun _ ↦ (compProb_pos_iff.mpr hε1).le)
              (fun _ ↦ (compProb_lt_one_iff.mpr hε0).le)).toProbDist ![true]) = ε := by
      rw [prodBernoulliPMF_toProbDist_apply, prodBernoulliPMF_toProbDist_apply,
        Fin.prod_univ_one, Fin.prod_univ_one]
      simp only [Matrix.cons_val_zero, ↓reduceIte]
      apply min_eq_left
      simp only [compProb_apply]
      linarith
    rw [hf, ht]
    ring
  · have hsq_lt : ε ^ 2 < ε * compProb ε := by
      simp only [compProb_apply]
      nlinarith
    calc
      ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε0.le).symm
      _ < Real.sqrt (ε * compProb ε) := Real.sqrt_lt_sqrt (sq_nonneg ε) hsq_lt

/-- Exact Bayes-optimal error probability for the asymmetric counterexample family
(`alt2025.tex`, lines 736–751): $n = 2$, $\theta = 1/2$, $\psi = (1, 0)$, and
$\eta = (1 - \varepsilon, \varepsilon)$ for $\varepsilon \in (0, 1)$, where
$\frac{1}{2} \|\mathrm{Ber}(\psi) \wedge \mathrm{Ber}(\bar{\eta})\|_1 =
\frac{1}{2}\varepsilon^2$. -/
theorem asymmetric_l2_counterexample_errorProb {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let ψ : Fin 2 → ℝ := ![1, 0]
    let η : Fin 2 → ℝ := ![1 - ε, ε]
    l1MinOverlap
        (fun x ↦ (1 / 2 : ℝ) *
          (prodBernoulliPMF ψ
            (fun i ↦ by fin_cases i <;> norm_num [ψ])
            (fun i ↦ by fin_cases i <;> norm_num [ψ])).toProbDist x)
        (fun x ↦ compProb (1 / 2 : ℝ) *
          (prodBernoulliPMF (fun i ↦ compProb (η i))
            (fun i ↦ by fin_cases i <;> simp [η, compProb_apply] <;> linarith)
            (fun i ↦ by fin_cases i <;> simp [η, compProb_apply] <;> linarith)).toProbDist x) =
      (1 / 2 : ℝ) * ε ^ 2 := by
  intro ψ η
  rw [compProb_half, l1MinOverlap_const_mul (by norm_num), l1MinOverlap_apply, sum_fin_two_bool]
  have hff :
      min ((prodBernoulliPMF ψ (fun i ↦ by fin_cases i <;> norm_num [ψ])
            (fun i ↦ by fin_cases i <;> norm_num [ψ])).toProbDist ![false, false])
        ((prodBernoulliPMF (fun i ↦ compProb (η i))
            (fun i ↦ by fin_cases i <;> simp [η, compProb_apply] <;> linarith)
            (fun i ↦ by fin_cases i <;> simp [η, compProb_apply] <;> linarith)).toProbDist
          ![false, false]) = 0 := by
    rw [prodBernoulliPMF_toProbDist_apply, prodBernoulliPMF_toProbDist_apply,
      Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Bool.false_eq_true, ↓reduceIte, ψ, η, compProb_apply]
    have h0 : (1 - (1 : ℝ)) * (1 - 0) = 0 := by norm_num
    rw [h0]
    exact min_eq_left (mul_nonneg (by linarith) (by linarith))
  have hft :
      min ((prodBernoulliPMF ψ (fun i ↦ by fin_cases i <;> norm_num [ψ])
            (fun i ↦ by fin_cases i <;> norm_num [ψ])).toProbDist ![false, true])
        ((prodBernoulliPMF (fun i ↦ compProb (η i))
            (fun i ↦ by fin_cases i <;> simp [η, compProb_apply] <;> linarith)
            (fun i ↦ by fin_cases i <;> simp [η, compProb_apply] <;> linarith)).toProbDist
          ![false, true]) = 0 := by
    rw [prodBernoulliPMF_toProbDist_apply, prodBernoulliPMF_toProbDist_apply,
      Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Bool.false_eq_true, ↓reduceIte, ψ, η, compProb_apply]
    have h0 : (1 - (1 : ℝ)) * 0 = 0 := by norm_num
    rw [h0]
    exact min_eq_left (mul_nonneg (by linarith) (by linarith))
  have htf :
      min ((prodBernoulliPMF ψ (fun i ↦ by fin_cases i <;> norm_num [ψ])
            (fun i ↦ by fin_cases i <;> norm_num [ψ])).toProbDist ![true, false])
        ((prodBernoulliPMF (fun i ↦ compProb (η i))
            (fun i ↦ by fin_cases i <;> simp [η, compProb_apply] <;> linarith)
            (fun i ↦ by fin_cases i <;> simp [η, compProb_apply] <;> linarith)).toProbDist
          ![true, false]) = ε ^ 2 := by
    rw [prodBernoulliPMF_toProbDist_apply, prodBernoulliPMF_toProbDist_apply,
      Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ↓reduceIte, Bool.false_eq_true, ψ, η, compProb_apply]
    have h1 : (1 : ℝ) * (1 - 0) = 1 := by norm_num
    have h2 : (1 - (1 - ε)) * (1 - (1 - ε)) = ε ^ 2 := by ring
    rw [h1, h2]
    apply min_eq_right
    nlinarith
  have htt :
      min ((prodBernoulliPMF ψ (fun i ↦ by fin_cases i <;> norm_num [ψ])
            (fun i ↦ by fin_cases i <;> norm_num [ψ])).toProbDist ![true, true])
        ((prodBernoulliPMF (fun i ↦ compProb (η i))
            (fun i ↦ by fin_cases i <;> simp [η, compProb_apply] <;> linarith)
            (fun i ↦ by fin_cases i <;> simp [η, compProb_apply] <;> linarith)).toProbDist
          ![true, true]) = 0 := by
    rw [prodBernoulliPMF_toProbDist_apply, prodBernoulliPMF_toProbDist_apply,
      Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ↓reduceIte, ψ, η, compProb_apply, mul_zero]
    exact min_eq_left (mul_nonneg (by linarith) (by linarith))
  rw [hff, hft, htf, htt]
  ring

/-- Closed-form evaluation of the putative $\ell_2$ lower bound (`alt2025.tex`, lines 752–770)
for $n = 2$, $\theta = 1/2$, $\psi = (1, 0)$, and $\eta = (1 - \varepsilon, \varepsilon)$:
$\min\{\theta, \bar{\theta}\} \cdot 2^2 \sqrt{\prod_{i=1}^2 \pi_i \bar{\pi}_i}
\exp\left(-\frac{1}{2} \|\gamma\|_2\right) = \varepsilon \left(1 - \frac{\varepsilon}{2}\right)
\left(\frac{\varepsilon}{2 - \varepsilon}\right)^{1 / \sqrt{2}}$. -/
theorem asymmetric_l2_counterexample_putative_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let ψ : Fin 2 → ℝ := ![1, 0]
    let η : Fin 2 → ℝ := ![1 - ε, ε]
    min (1 / 2 : ℝ) (compProb (1 / 2 : ℝ)) * (2 : ℝ) ^ 2 *
        Real.sqrt (∏ i : Fin 2, balancedAccuracy ψ η i * compProb (balancedAccuracy ψ η i)) *
        Real.exp (-(1 / 2 : ℝ) *
          Real.sqrt (∑ i : Fin 2,
            (Real.log (balancedAccuracy ψ η i / compProb (balancedAccuracy ψ η i))) ^ 2)) =
      ε * (1 - ε / 2) * (ε / (2 - ε)) ^ ((1 : ℝ) / Real.sqrt 2) := by
  intro ψ η
  have hπ0 : balancedAccuracy ψ η 0 = 1 - ε / 2 := by
    simp only [ψ, η, balancedAccuracy_apply, Matrix.cons_val_zero]
    ring
  have hπ1 : balancedAccuracy ψ η 1 = ε / 2 := by
    simp only [ψ, η, balancedAccuracy_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hprod :
      (∏ i : Fin 2, balancedAccuracy ψ η i * compProb (balancedAccuracy ψ η i)) =
        ((ε / 2) * (1 - ε / 2)) ^ 2 := by
    rw [Fin.prod_univ_two, hπ0, hπ1]
    simp only [compProb_apply]
    ring
  have hratio_ge : 1 ≤ (2 - ε) / ε := (one_le_div hε0).mpr (by linarith)
  have hlog_nonneg : 0 ≤ Real.log ((2 - ε) / ε) := Real.log_nonneg hratio_ge
  have hγ0 :
      Real.log (balancedAccuracy ψ η 0 / compProb (balancedAccuracy ψ η 0)) =
        Real.log ((2 - ε) / ε) := by
    rw [hπ0]
    simp only [compProb_apply]
    congr 1
    field_simp [hε0.ne']
    ring
  have hγ1 :
      Real.log (balancedAccuracy ψ η 1 / compProb (balancedAccuracy ψ η 1)) =
        -Real.log ((2 - ε) / ε) := by
    rw [hπ1]
    simp only [compProb_apply, ← Real.log_inv]
    congr 1
    field_simp
  have hnorm :
      Real.sqrt (∑ i : Fin 2,
        (Real.log (balancedAccuracy ψ η i / compProb (balancedAccuracy ψ η i))) ^ 2) =
      Real.sqrt 2 * Real.log ((2 - ε) / ε) := by
    rw [Fin.sum_univ_two, hγ0, hγ1]
    have hsq :
        (Real.log ((2 - ε) / ε)) ^ 2 + (-Real.log ((2 - ε) / ε)) ^ 2 =
          2 * (Real.log ((2 - ε) / ε)) ^ 2 := by ring
    rw [hsq, Real.sqrt_mul (by norm_num), Real.sqrt_sq hlog_nonneg]
  have hexp_eq :
      Real.exp (-(1 / 2 : ℝ) * (Real.sqrt 2 * Real.log ((2 - ε) / ε))) =
        (ε / (2 - ε)) ^ ((1 : ℝ) / Real.sqrt 2) := by
    have hcoeff :
        -(1 / 2 : ℝ) * (Real.sqrt 2 * Real.log ((2 - ε) / ε)) =
          ((1 : ℝ) / Real.sqrt 2) * Real.log (ε / (2 - ε)) := by
      have hinv : Real.log (ε / (2 - ε)) = -Real.log ((2 - ε) / ε) := by
        rw [← Real.log_inv]
        congr 1
        field_simp
      rw [hinv]
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc
        -(1 / 2 : ℝ) * (Real.sqrt 2 * Real.log ((2 - ε) / ε))
          = -(1 / (Real.sqrt 2 * Real.sqrt 2)) * (Real.sqrt 2 * Real.log ((2 - ε) / ε)) := by
            rw [hsq2]
        _ = ((1 : ℝ) / Real.sqrt 2) * (-Real.log ((2 - ε) / ε)) := by
            field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
    rw [hcoeff, ← Real.log_rpow (div_pos hε0 (by linarith)),
      Real.exp_log (Real.rpow_pos_of_pos (div_pos hε0 (by linarith)) _)]
  have hbase_nonneg : 0 ≤ (ε / 2) * (1 - ε / 2) :=
    mul_nonneg (by linarith) (by linarith)
  rw [compProb_half, min_self, hprod, Real.sqrt_sq hbase_nonneg, hnorm, hexp_eq]
  ring

/-- Explicit disproof (`alt2025.tex`, lines 732–774): at $\varepsilon = 1/100 \in (0, 1)$, the
putative $\ell_2$ lower bound strictly exceeds the true minimum error probability
$\frac{1}{2}\varepsilon^2$. -/
theorem asymmetric_l2_counterexample_violation :
    let ε : ℝ := 1 / 100
    let ψ : Fin 2 → ℝ := ![1, 0]
    let η : Fin 2 → ℝ := ![1 - ε, ε]
    l1MinOverlap
        (fun x ↦ (1 / 2 : ℝ) *
          (prodBernoulliPMF ψ
            (fun i ↦ by fin_cases i <;> norm_num [ψ])
            (fun i ↦ by fin_cases i <;> norm_num [ψ])).toProbDist x)
        (fun x ↦ compProb (1 / 2 : ℝ) *
          (prodBernoulliPMF (fun i ↦ compProb (η i))
            (fun i ↦ by fin_cases i <;> norm_num [η, ε, compProb_apply])
            (fun i ↦ by fin_cases i <;> norm_num [η, ε, compProb_apply])).toProbDist x) <
      min (1 / 2 : ℝ) (compProb (1 / 2 : ℝ)) * (2 : ℝ) ^ 2 *
        Real.sqrt (∏ i : Fin 2, balancedAccuracy ψ η i * compProb (balancedAccuracy ψ η i)) *
        Real.exp (-(1 / 2 : ℝ) *
          Real.sqrt (∑ i : Fin 2,
            (Real.log (balancedAccuracy ψ η i / compProb (balancedAccuracy ψ η i))) ^ 2)) := by
  intro ε ψ η
  rw [asymmetric_l2_counterexample_errorProb (by norm_num : (0 : ℝ) < ε) (by norm_num : ε < 1),
    asymmetric_l2_counterexample_putative_bound (by norm_num : (0 : ℝ) < ε) (by norm_num : ε < 1)]
  have hexp_lt : (1 : ℝ) / Real.sqrt 2 < 3 / 4 := by
    have hsqrt_gt : (4 : ℝ) / 3 < Real.sqrt 2 := by
      calc
        (4 : ℝ) / 3 = Real.sqrt (((4 : ℝ) / 3) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
    linarith
  have hbase_le : (1 / 256 : ℝ) ≤ ε / (2 - ε) := by
    norm_num [ε]
  have hrpow1 :
      (ε / (2 - ε)) ^ ((3 : ℝ) / 4) ≤ (ε / (2 - ε)) ^ ((1 : ℝ) / Real.sqrt 2) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num [ε]) (by norm_num [ε]) hexp_lt.le
  have hrpow2 :
      ((1 / 256 : ℝ)) ^ ((3 : ℝ) / 4) ≤ (ε / (2 - ε)) ^ ((3 : ℝ) / 4) :=
    Real.rpow_le_rpow (by norm_num) hbase_le (by norm_num)
  have h256 : ((1 / 256 : ℝ)) ^ ((3 : ℝ) / 4) = 1 / 64 := by
    have h1 : (1 / 256 : ℝ) = ((1 / 4 : ℝ)) ^ (4 : ℝ) := by norm_num
    rw [h1, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hge : (1 / 64 : ℝ) ≤ (ε / (2 - ε)) ^ ((1 : ℝ) / Real.sqrt 2) := by
    linarith [hrpow1, hrpow2, h256]
  have hpos_pref : (0 : ℝ) < ε * (1 - ε / 2) := by norm_num [ε]
  calc
    (1 / 2 : ℝ) * ε ^ 2 < ε * (1 - ε / 2) * (1 / 64 : ℝ) := by norm_num [ε]
    _ ≤ ε * (1 - ε / 2) * (ε / (2 - ε)) ^ ((1 : ℝ) / Real.sqrt 2) :=
        mul_le_mul_of_nonneg_left hge hpos_pref.le

/-- Exact Bayes-optimal error probability for the symmetric non-tightness example
(`alt2025.tex`, lines 776–782): for $n = 2$, $\theta = 1/2$, and $p = (\varepsilon, \varepsilon)$
with $0 < \varepsilon < 1/2$, $\mathbb{P}(f^{\mathrm{OPT}}(X) \neq Y) = \varepsilon$. -/
theorem symm_nontight_errorProb {ε : ℝ} (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) :
    let p : Fin 2 → ℝ := ![ε, ε]
    errorProb (1 / 2) (by norm_num) (by norm_num) p p
        (fun i ↦ by fin_cases i <;> dsimp [p] <;> linarith)
        (fun i ↦ by fin_cases i <;> dsimp [p] <;> linarith)
        (fun i ↦ by fin_cases i <;> dsimp [p] <;> linarith)
        (fun i ↦ by fin_cases i <;> dsimp [p] <;> linarith)
        (bayesOptimalRule (1 / 2) p p) = ε := by
  intro p
  have hp0 : ∀ i, 0 < p i := fun i ↦ by fin_cases i <;> dsimp [p] <;> linarith
  have hp1 : ∀ i, p i < 1 := fun i ↦ by fin_cases i <;> dsimp [p] <;> linarith
  rw [errorProb_bayesOptimalRule_symm_half hp0 hp1, l1MinOverlap_apply, sum_fin_two_bool]
  have hff :
      min ((prodBernoulliPMF p (fun i ↦ (hp0 i).le) (fun i ↦ (hp1 i).le)).toProbDist
            ![false, false])
        ((prodBernoulliPMF (fun i ↦ compProb (p i))
            (fun i ↦ (compProb_pos_iff.mpr (hp1 i)).le)
            (fun i ↦ (compProb_lt_one_iff.mpr (hp0 i)).le)).toProbDist ![false, false]) =
      ε ^ 2 := by
    rw [prodBernoulliPMF_toProbDist_apply, prodBernoulliPMF_toProbDist_apply,
      Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Bool.false_eq_true, ↓reduceIte, p, compProb_apply]
    have h1 : (1 - ε) * (1 - ε) = (1 - ε) ^ 2 := by ring
    have h2 : (1 - (1 - ε)) * (1 - (1 - ε)) = ε ^ 2 := by ring
    rw [h1, h2]
    apply min_eq_right
    nlinarith
  have hft :
      min ((prodBernoulliPMF p (fun i ↦ (hp0 i).le) (fun i ↦ (hp1 i).le)).toProbDist
            ![false, true])
        ((prodBernoulliPMF (fun i ↦ compProb (p i))
            (fun i ↦ (compProb_pos_iff.mpr (hp1 i)).le)
            (fun i ↦ (compProb_lt_one_iff.mpr (hp0 i)).le)).toProbDist ![false, true]) =
      ε * (1 - ε) := by
    rw [prodBernoulliPMF_toProbDist_apply, prodBernoulliPMF_toProbDist_apply,
      Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Bool.false_eq_true, ↓reduceIte, p, compProb_apply]
    have h1 : (1 - ε) * ε = ε * (1 - ε) := by ring
    have h2 : (1 - (1 - ε)) * (1 - ε) = ε * (1 - ε) := by ring
    rw [h1, h2, min_self]
  have htf :
      min ((prodBernoulliPMF p (fun i ↦ (hp0 i).le) (fun i ↦ (hp1 i).le)).toProbDist
            ![true, false])
        ((prodBernoulliPMF (fun i ↦ compProb (p i))
            (fun i ↦ (compProb_pos_iff.mpr (hp1 i)).le)
            (fun i ↦ (compProb_lt_one_iff.mpr (hp0 i)).le)).toProbDist ![true, false]) =
      ε * (1 - ε) := by
    rw [prodBernoulliPMF_toProbDist_apply, prodBernoulliPMF_toProbDist_apply,
      Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ↓reduceIte, Bool.false_eq_true, p, compProb_apply]
    have h2 : (1 - ε) * (1 - (1 - ε)) = ε * (1 - ε) := by ring
    rw [h2, min_self]
  have htt :
      min ((prodBernoulliPMF p (fun i ↦ (hp0 i).le) (fun i ↦ (hp1 i).le)).toProbDist
            ![true, true])
        ((prodBernoulliPMF (fun i ↦ compProb (p i))
            (fun i ↦ (compProb_pos_iff.mpr (hp1 i)).le)
            (fun i ↦ (compProb_lt_one_iff.mpr (hp0 i)).le)).toProbDist ![true, true]) =
      ε ^ 2 := by
    rw [prodBernoulliPMF_toProbDist_apply, prodBernoulliPMF_toProbDist_apply,
      Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ↓reduceIte, p, compProb_apply, ← sq]
    apply min_eq_left
    nlinarith
  rw [hff, hft, htf, htt]
  ring

/-- Closed-form evaluation of Theorem `thm:lb-symm`'s lower bound (`alt2025.tex`, lines 783–803)
for $n = 2$, $\theta = 1/2$, and $p = (\varepsilon, \varepsilon)$ with $0 < \varepsilon < 1/2$:
$2 \varepsilon (1 - \varepsilon)
\left(\frac{\varepsilon}{1 - \varepsilon}\right)^{1 / \sqrt{2}}$. -/
theorem symm_nontight_lowerBound {ε : ℝ} (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) :
    let p : Fin 2 → ℝ := ![ε, ε]
    min (1 / 2 : ℝ) (compProb (1 / 2 : ℝ)) * (2 : ℝ) ^ 2 *
        Real.sqrt (∏ i : Fin 2, p i * compProb (p i)) *
        Real.exp (-(1 / 2 : ℝ) *
          Real.sqrt (∑ i : Fin 2, (Real.log (p i / compProb (p i))) ^ 2)) =
      2 * ε * (1 - ε) * (ε / (1 - ε)) ^ ((1 : ℝ) / Real.sqrt 2) := by
  intro p
  have hprod : (∏ i : Fin 2, p i * compProb (p i)) = (ε * (1 - ε)) ^ 2 := by
    rw [Fin.prod_univ_two]
    simp [p, compProb_apply, sq]
  have hratio_ge : 1 ≤ (1 - ε) / ε := (one_le_div hε0).mpr (by linarith)
  have hlog_nonneg : 0 ≤ Real.log ((1 - ε) / ε) := Real.log_nonneg hratio_ge
  have hw0 : Real.log (p 0 / compProb (p 0)) = -Real.log ((1 - ε) / ε) := by
    simp only [Matrix.cons_val_zero, p, compProb_apply, ← Real.log_inv]
    congr 1
    field_simp
  have hw1 : Real.log (p 1 / compProb (p 1)) = -Real.log ((1 - ε) / ε) := by
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, p, compProb_apply, ← Real.log_inv]
    congr 1
    field_simp
  have hnorm :
      Real.sqrt (∑ i : Fin 2, (Real.log (p i / compProb (p i))) ^ 2) =
        Real.sqrt 2 * Real.log ((1 - ε) / ε) := by
    rw [Fin.sum_univ_two, hw0, hw1]
    have hsq :
        (-Real.log ((1 - ε) / ε)) ^ 2 + (-Real.log ((1 - ε) / ε)) ^ 2 =
          2 * (Real.log ((1 - ε) / ε)) ^ 2 := by ring
    rw [hsq, Real.sqrt_mul (by norm_num), Real.sqrt_sq hlog_nonneg]
  have hexp_eq :
      Real.exp (-(1 / 2 : ℝ) * (Real.sqrt 2 * Real.log ((1 - ε) / ε))) =
        (ε / (1 - ε)) ^ ((1 : ℝ) / Real.sqrt 2) := by
    have hcoeff :
        -(1 / 2 : ℝ) * (Real.sqrt 2 * Real.log ((1 - ε) / ε)) =
          ((1 : ℝ) / Real.sqrt 2) * Real.log (ε / (1 - ε)) := by
      have hinv : Real.log (ε / (1 - ε)) = -Real.log ((1 - ε) / ε) := by
        rw [← Real.log_inv]
        congr 1
        field_simp
      rw [hinv]
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc
        -(1 / 2 : ℝ) * (Real.sqrt 2 * Real.log ((1 - ε) / ε))
          = -(1 / (Real.sqrt 2 * Real.sqrt 2)) * (Real.sqrt 2 * Real.log ((1 - ε) / ε)) := by
            rw [hsq2]
        _ = ((1 : ℝ) / Real.sqrt 2) * (-Real.log ((1 - ε) / ε)) := by
            field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
    rw [hcoeff, ← Real.log_rpow (div_pos hε0 (by linarith)),
      Real.exp_log (Real.rpow_pos_of_pos (div_pos hε0 (by linarith)) _)]
  have hbase_nonneg : 0 ≤ ε * (1 - ε) := mul_nonneg hε0.le (by linarith)
  rw [compProb_half, min_self, hprod, Real.sqrt_sq hbase_nonneg, hnorm, hexp_eq]
  ring

/-- Literal unscaled expression in `eq:fopt` (`alt2025.tex`, lines 324–340) omitting the factor
of $2$ on $\log(\theta / (1 - \theta))$. -/
noncomputable def literalFoptScore {n : ℕ} (θ : ℝ) (ψ η : Fin n → ℝ)
    (x : Fin n → Bool) : ℝ :=
  Real.log (θ / compProb θ) +
    ∑ i : Fin n,
      ((if x i then (1 : ℝ) else -1) * Real.log (expertAlpha (ψ i) (η i)) +
        Real.log (expertBeta (ψ i) (η i)))

/-- Counterexample demonstrating the discrepancy in `eq:fopt` (`alt2025.tex`, lines 324–340):
for $n = 1$, $\theta = 1/5$, $\psi_0 = \eta_0 = 3/4$, and $x = (\mathrm{true})$, the literal
expression `literalFoptScore` equals $\log(9/4) > 0$, whereas the true Bayes-optimal rule
`bayesOptimalRule` outputs `false` and achieves strictly smaller error probability
($4/20 < 5/20$) than thresholding `literalFoptScore` at $0$. -/
theorem erratum_fopt_counterexample :
    let θ : ℝ := 1 / 5
    let ψ : Fin 1 → ℝ := ![3 / 4]
    let η : Fin 1 → ℝ := ![3 / 4]
    let x : Fin 1 → Bool := ![true]
    0 < literalFoptScore θ ψ η x ∧
      bayesOptimalRule θ ψ η x = false ∧
      errorProb θ (by norm_num) (by norm_num) ψ η
          (fun i ↦ by fin_cases i; simp [ψ]; norm_num)
          (fun i ↦ by fin_cases i; simp [ψ]; norm_num)
          (fun i ↦ by fin_cases i; simp [η]; norm_num)
          (fun i ↦ by fin_cases i; simp [η]; norm_num)
          (bayesOptimalRule θ ψ η) <
        errorProb θ (by norm_num) (by norm_num) ψ η
          (fun i ↦ by fin_cases i; simp [ψ]; norm_num)
          (fun i ↦ by fin_cases i; simp [ψ]; norm_num)
          (fun i ↦ by fin_cases i; simp [η]; norm_num)
          (fun i ↦ by fin_cases i; simp [η]; norm_num)
          (fun y ↦ decide (0 ≤ literalFoptScore θ ψ η y)) := by
  intro θ ψ η x
  have hα : expertAlpha (ψ 0) (η 0) = 9 := by
    rw [expertAlpha_apply]
    norm_num [ψ, η, compProb_apply]
  have hβ : expertBeta (ψ 0) (η 0) = 1 := by
    rw [expertBeta_apply]
    norm_num [ψ, η, compProb_apply]
  have hθ : θ / compProb θ = 1 / 4 := by
    norm_num [θ, compProb_apply]
  have hlit_true : literalFoptScore θ ψ η ![true] = Real.log (9 / 4) := by
    rw [literalFoptScore, Fin.sum_univ_one, hθ, hα, hβ]
    simp only [Matrix.cons_val_zero, ↓reduceIte, one_mul, Real.log_one, add_zero]
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hlit_false : literalFoptScore θ ψ η ![false] = Real.log (1 / 36) := by
    rw [literalFoptScore, Fin.sum_univ_one, hθ, hα, hβ]
    simp only [Matrix.cons_val_zero, Bool.false_eq_true, ↓reduceIte, neg_one_mul, Real.log_one,
      add_zero, ← Real.log_inv]
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hlit : literalFoptScore θ ψ η x = Real.log (9 / 4) := hlit_true
  have hopt_false : bayesOptimalRule θ ψ η x = false := by
    rw [Bool.eq_false_iff, ne_eq, bayesOptimalRule_eq_true_iff (by norm_num) (by norm_num)
      (fun i ↦ by fin_cases i; simp [ψ])
      (fun i ↦ by fin_cases i; simp [ψ]; norm_num)
      (fun i ↦ by fin_cases i; simp [η])
      (fun i ↦ by fin_cases i; simp [η]; norm_num)]
    rw [prodBernoulliPMF_toProbDist_apply, prodBernoulliPMF_toProbDist_apply,
      Fin.prod_univ_one, Fin.prod_univ_one]
    simp only [Matrix.cons_val_zero, ↓reduceIte, θ, ψ, η, x, compProb_apply]
    intro h
    norm_num at h
  have herr_opt :
      errorProb θ (by norm_num) (by norm_num) ψ η
        (fun i ↦ by fin_cases i; simp [ψ]; norm_num)
        (fun i ↦ by fin_cases i; simp [ψ]; norm_num)
        (fun i ↦ by fin_cases i; simp [η]; norm_num)
        (fun i ↦ by fin_cases i; simp [η]; norm_num)
        (bayesOptimalRule θ ψ η) = 4 / 20 := by
    rw [errorProb_bayesOptimalRule (by norm_num) (by norm_num)
      (fun i ↦ by fin_cases i; simp [ψ])
      (fun i ↦ by fin_cases i; simp [ψ]; norm_num)
      (fun i ↦ by fin_cases i; simp [η])
      (fun i ↦ by fin_cases i; simp [η]; norm_num),
      l1MinOverlap_apply, sum_fin_one_bool]
    rw [prodBernoulliPMF_toProbDist_apply, prodBernoulliPMF_toProbDist_apply,
      prodBernoulliPMF_toProbDist_apply, prodBernoulliPMF_toProbDist_apply,
      Fin.prod_univ_one, Fin.prod_univ_one, Fin.prod_univ_one, Fin.prod_univ_one]
    simp only [Matrix.cons_val_zero, Bool.false_eq_true, ↓reduceIte, θ, ψ, η, compProb_apply]
    norm_num
  have hdec_false : decide (0 ≤ literalFoptScore θ ψ η ![false]) = false := by
    rw [hlit_false, decide_eq_false_iff_not, not_le]
    exact Real.log_neg (by norm_num) (by norm_num)
  have hdec_true : decide (0 ≤ literalFoptScore θ ψ η ![true]) = true := by
    rw [hlit_true, decide_eq_true_eq]
    exact (Real.log_pos (by norm_num)).le
  have herr_lit :
      errorProb θ (by norm_num) (by norm_num) ψ η
        (fun i ↦ by fin_cases i; simp [ψ]; norm_num)
        (fun i ↦ by fin_cases i; simp [ψ]; norm_num)
        (fun i ↦ by fin_cases i; simp [η]; norm_num)
        (fun i ↦ by fin_cases i; simp [η]; norm_num)
        (fun y ↦ decide (0 ≤ literalFoptScore θ ψ η y)) = 5 / 20 := by
    rw [errorProb_eq_sum_pointwise, sum_fin_one_bool, hdec_false, hdec_true]
    rw [prodBernoulliPMF_toProbDist_apply, prodBernoulliPMF_toProbDist_apply,
      prodBernoulliPMF_toProbDist_apply, prodBernoulliPMF_toProbDist_apply,
      Fin.prod_univ_one, Fin.prod_univ_one, Fin.prod_univ_one, Fin.prod_univ_one]
    simp only [Matrix.cons_val_zero, Bool.false_eq_true, ↓reduceIte, θ, ψ, η, compProb_apply]
    norm_num
  refine ⟨?_, hopt_false, ?_⟩
  · rw [hlit]
    exact Real.log_pos (by norm_num)
  · rw [herr_opt, herr_lit]
    norm_num

end Papers.arxiv_2407_16642
