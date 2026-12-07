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

public import Papers.arxiv_2407_16642.Model
public import PaperLib.Probability.ProbabilityMassFunction.SimplexRounding

/-!
# Scheffé's Identity, Bayes Optimality, and Exact Optimal Error Probability

Formalizes Scheffé's identity (`eq:lecam-scheffe`), the Neyman–Pearson / Bayes-optimality
principle (`eq:NP`), tie-breaking invariance (`rem:ties`), and the exact optimal error
probability formula (`thm:errp`) from Kontorovich and Avital (`arXiv:2407.16642v4`, Sections 1,
3, and 4.1).

## Main declarations

- `Papers.arxiv_2407_16642.l1MinOverlap`: the $\ell_1$ overlap
  $\|p \wedge q\|_1 = \sum_x \min(p(x), q(x))$.
- `Papers.arxiv_2407_16642.l1MinOverlap_eq_one_sub_finTvDist`: Scheffé's identity
  $\|P \wedge Q\|_1 = 1 - \|P - Q\|_{\mathrm{TV}}$.
- `Papers.arxiv_2407_16642.min_le_errorProb`: Bayes optimality of the minimum overlap bound
  among all decision rules.
- `Papers.arxiv_2407_16642.errorProb_eq_l1MinOverlap_of_bayesOptimal`: invariance of the
  minimum error probability across all optimal tie-breaking rules (`rem:ties`).
- `Papers.arxiv_2407_16642.errorProb_bayesOptimalRule`: Theorem `thm:errp`, establishing
  $\mathbb{P}(f^{\mathrm{OPT}}(X) \neq Y) = \|\theta P \wedge \bar{\theta} Q\|_1$.

## Source correspondence

- `alt2025.tex`, Section 1 (`eq:lecam-scheffe`, `rem:ties`), Section 2 (`eq:err=1-tv`),
  Section 3 (`thm:errp`), and Section 4.1 (`eq:NP`, `eq:mu1`, `eq:nu0`).
-/

public section

namespace Papers.arxiv_2407_16642

open scoped BigOperators
open MeasureTheory ProbabilityTheory

/-- Pointwise minimum overlap $\|p \wedge q\|_1 := \sum_{x \in \Omega} \min(p(x), q(x))$. -/
def l1MinOverlap {Ω : Type*} [Fintype Ω] (p q : Ω → ℝ) : ℝ :=
  ∑ x : Ω, min (p x) (q x)

lemma l1MinOverlap_def {Ω : Type*} [Fintype Ω] (p q : Ω → ℝ) :
    l1MinOverlap p q = ∑ x : Ω, min (p x) (q x) := by
  unfold l1MinOverlap
  rfl

lemma l1MinOverlap_apply {Ω : Type*} [Fintype Ω] (p q : Ω → ℝ) :
    l1MinOverlap p q = ∑ x : Ω, min (p x) (q x) := by
  unfold l1MinOverlap
  rfl

lemma l1MinOverlap_comm {Ω : Type*} [Fintype Ω] (p q : Ω → ℝ) :
    l1MinOverlap p q = l1MinOverlap q p := by
  simp only [l1MinOverlap_apply, min_comm]

lemma l1MinOverlap_nonneg {Ω : Type*} [Fintype Ω] {p q : Ω → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) :
    0 ≤ l1MinOverlap p q := by
  rw [l1MinOverlap_apply]
  exact Finset.sum_nonneg fun x _ ↦ le_min (hp x) (hq x)

lemma min_mul_le_mul_min {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    min a b * min u v ≤ min (a * u) (b * v) := by
  refine le_min ?_ ?_
  · exact mul_le_mul (min_le_left a b) (min_le_left u v) (le_min hu hv) ha
  · exact mul_le_mul (min_le_right a b) (min_le_right u v) (le_min hu hv) hb

lemma mul_l1MinOverlap_le {Ω : Type*} [Fintype Ω] {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {p q : Ω → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) :
    min a b * l1MinOverlap p q ≤ l1MinOverlap (fun x ↦ a * p x) (fun x ↦ b * q x) := by
  rw [l1MinOverlap_apply, l1MinOverlap_apply, Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ ↦ min_mul_le_mul_min ha hb (hp x) (hq x)

lemma l1MinOverlap_const_mul {Ω : Type*} [Fintype Ω] {c : ℝ} (hc : 0 ≤ c) (p q : Ω → ℝ) :
    l1MinOverlap (fun x ↦ c * p x) (fun x ↦ c * q x) = c * l1MinOverlap p q := by
  simp only [l1MinOverlap_apply, ← mul_min_of_nonneg _ _ hc, ← Finset.mul_sum]

lemma min_eq_half_add_sub_abs (a b : ℝ) :
    min a b = (1 / 2 : ℝ) * (a + b - |a - b|) := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, abs_of_nonpos (sub_nonpos.mpr hab)]
    ring
  · rw [min_eq_right hba, abs_of_nonneg (sub_nonneg.mpr hba)]
    ring

/-- Scheffé's identity (`eq:lecam-scheffe`): for two probability mass functions $P, Q$ on a finite
space $\Omega$, $\|P \wedge Q\|_1 = 1 - \|P - Q\|_{\mathrm{TV}}$. -/
theorem l1MinOverlap_eq_one_sub_finTvDist {Ω : Type*} [Fintype Ω] (P Q : PMF Ω) :
    l1MinOverlap P.toProbDist Q.toProbDist =
      1 - ProbabilityTheory.finTvDist P.toProbDist Q.toProbDist := by
  rw [l1MinOverlap_apply, ProbabilityTheory.finTvDist_apply]
  have hsumP : ∑ x : Ω, P.toProbDist x = 1 := P.isProbDist_toProbDist.sum_eq_one
  have hsumQ : ∑ x : Ω, Q.toProbDist x = 1 := Q.isProbDist_toProbDist.sum_eq_one
  calc
    ∑ x : Ω, min (P.toProbDist x) (Q.toProbDist x)
      = ∑ x : Ω, (1 / 2 : ℝ) *
          (P.toProbDist x + Q.toProbDist x - |P.toProbDist x - Q.toProbDist x|) := by
        refine Finset.sum_congr rfl fun x _ ↦ min_eq_half_add_sub_abs _ _
    _ = (1 / 2 : ℝ) *
          ((∑ x : Ω, P.toProbDist x) + (∑ x : Ω, Q.toProbDist x) -
            ∑ x : Ω, |P.toProbDist x - Q.toProbDist x|) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    _ = 1 - (1 / 2 : ℝ) * ∑ x : Ω, |P.toProbDist x - Q.toProbDist x| := by
        rw [hsumP, hsumQ]
        ring

/-- Scheffé's identity expressed in terms of Mathlib's `MeasureTheory.tvDist`. -/
theorem l1MinOverlap_eq_one_sub_half_tvDist {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (P Q : PMF Ω) :
    l1MinOverlap P.toProbDist Q.toProbDist =
      1 - (1 / 2 : ℝ) * MeasureTheory.tvDist P.toMeasure Q.toMeasure := by
  rw [l1MinOverlap_eq_one_sub_finTvDist,
    ProbabilityTheory.finTvDist_toProbDist_eq_half_tvDist]

/-- Bayes / Neyman–Pearson lower bound (`eq:NP`): every decision rule $f$ has error probability
at least $\|\theta P \wedge \bar{\theta} Q\|_1$. -/
theorem min_le_errorProb {n : ℕ} (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (ψ η : Fin n → ℝ) (hψ0 : ∀ i, 0 ≤ ψ i) (hψ1 : ∀ i, ψ i ≤ 1)
    (hη0 : ∀ i, 0 ≤ η i) (hη1 : ∀ i, η i ≤ 1)
    (f : (Fin n → Bool) → Bool) :
    l1MinOverlap
        (fun x ↦ θ * (prodBernoulliPMF ψ hψ0 hψ1).toProbDist x)
        (fun x ↦ compProb θ *
          (prodBernoulliPMF (fun i ↦ compProb (η i))
            (fun i ↦ compProb_nonneg_iff.mpr (hη1 i))
            (fun i ↦ compProb_le_one_iff.mpr (hη0 i))).toProbDist x) ≤
      errorProb θ hθ0 hθ1 ψ η hψ0 hψ1 hη0 hη1 f := by
  rw [l1MinOverlap_apply, errorProb_eq_sum_pointwise]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  cases f x
  · simp
  · simp

/-- Tie-breaking invariance (`rem:ties`): every Bayes-optimal decision rule (which predicts `true`
when $\theta P(x) > \bar{\theta} Q(x)$ and `false` when $\theta P(x) < \bar{\theta} Q(x)$,
breaking ties arbitrarily) achieves the exact same minimum error probability
$\|\theta P \wedge \bar{\theta} Q\|_1$. -/
theorem errorProb_eq_l1MinOverlap_of_bayesOptimal {n : ℕ} (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (ψ η : Fin n → ℝ) (hψ0 : ∀ i, 0 ≤ ψ i) (hψ1 : ∀ i, ψ i ≤ 1)
    (hη0 : ∀ i, 0 ≤ η i) (hη1 : ∀ i, η i ≤ 1)
    (f : (Fin n → Bool) → Bool)
    (hgt : ∀ x,
      compProb θ *
        (prodBernoulliPMF (fun i ↦ compProb (η i))
          (fun i ↦ compProb_nonneg_iff.mpr (hη1 i))
          (fun i ↦ compProb_le_one_iff.mpr (hη0 i))).toProbDist x <
        θ * (prodBernoulliPMF ψ hψ0 hψ1).toProbDist x → f x = true)
    (hlt : ∀ x,
      θ * (prodBernoulliPMF ψ hψ0 hψ1).toProbDist x <
        compProb θ *
          (prodBernoulliPMF (fun i ↦ compProb (η i))
            (fun i ↦ compProb_nonneg_iff.mpr (hη1 i))
            (fun i ↦ compProb_le_one_iff.mpr (hη0 i))).toProbDist x → f x = false) :
    errorProb θ hθ0 hθ1 ψ η hψ0 hψ1 hη0 hη1 f =
      l1MinOverlap
        (fun x ↦ θ * (prodBernoulliPMF ψ hψ0 hψ1).toProbDist x)
        (fun x ↦ compProb θ *
          (prodBernoulliPMF (fun i ↦ compProb (η i))
            (fun i ↦ compProb_nonneg_iff.mpr (hη1 i))
            (fun i ↦ compProb_le_one_iff.mpr (hη0 i))).toProbDist x) := by
  rw [errorProb_eq_sum_pointwise, l1MinOverlap_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  set a := θ * (prodBernoulliPMF ψ hψ0 hψ1).toProbDist x
  set b := compProb θ *
    (prodBernoulliPMF (fun i ↦ compProb (η i))
      (fun i ↦ compProb_nonneg_iff.mpr (hη1 i))
      (fun i ↦ compProb_le_one_iff.mpr (hη0 i))).toProbDist x
  rcases lt_trichotomy a b with hab | heq | hba
  · rw [hlt x hab]
    simp [min_eq_left hab.le]
  · cases f x <;> simp [heq]
  · rw [hgt x hba]
    simp [min_eq_right hba.le]

/-- Theorem `thm:errp`: for conditionally independent experts with sensitivities
$\psi \in (0, 1)^n$, specificities $\eta \in (0, 1)^n$, and prior $\theta \in (0, 1)$, the
Bayes-optimal decision rule $f^{\mathrm{OPT}}$ satisfies
$\mathbb{P}(f^{\mathrm{OPT}}(X) \neq Y) = \|\theta P \wedge \bar{\theta} Q\|_1$, where
$P = \mathrm{Ber}(\psi)$ and $Q = \mathrm{Ber}(\bar{\eta})$. -/
theorem errorProb_bayesOptimalRule {n : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {ψ η : Fin n → ℝ} (hψ0 : ∀ i, 0 < ψ i) (hψ1 : ∀ i, ψ i < 1)
    (hη0 : ∀ i, 0 < η i) (hη1 : ∀ i, η i < 1) :
    errorProb θ hθ0.le hθ1.le ψ η
        (fun i ↦ (hψ0 i).le) (fun i ↦ (hψ1 i).le)
        (fun i ↦ (hη0 i).le) (fun i ↦ (hη1 i).le)
        (bayesOptimalRule θ ψ η) =
      l1MinOverlap
        (fun x ↦ θ * (prodBernoulliPMF ψ (fun i ↦ (hψ0 i).le) (fun i ↦ (hψ1 i).le)).toProbDist x)
        (fun x ↦ compProb θ *
          (prodBernoulliPMF (fun i ↦ compProb (η i))
            (fun i ↦ (compProb_pos_iff.mpr (hη1 i)).le)
            (fun i ↦ (compProb_lt_one_iff.mpr (hη0 i)).le)).toProbDist x) := by
  refine errorProb_eq_l1MinOverlap_of_bayesOptimal θ hθ0.le hθ1.le ψ η
    (fun i ↦ (hψ0 i).le) (fun i ↦ (hψ1 i).le)
    (fun i ↦ (hη0 i).le) (fun i ↦ (hη1 i).le)
    (bayesOptimalRule θ ψ η) ?_ ?_
  · intro x hlt
    rw [bayesOptimalRule_eq_true_iff hθ0 hθ1 hψ0 hψ1 hη0 hη1]
    exact hlt.le
  · intro x hgt
    rw [Bool.eq_false_iff, ne_eq, bayesOptimalRule_eq_true_iff hθ0 hθ1 hψ0 hψ1 hη0 hη1]
    exact not_le.mpr hgt

/-- Symmetric unbiased specialization (`eq:err=1-tv`): for symmetric experts $\psi = \eta = p$ and
prior $\theta = 1/2$, $\mathbb{P}(f^{\mathrm{OPT}}(X) \neq Y) = \frac{1}{2} \|\mathrm{Ber}(p) \wedge
\mathrm{Ber}(\bar{p})\|_1$. -/
theorem errorProb_bayesOptimalRule_symm_half {n : ℕ}
    {p : Fin n → ℝ} (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1) :
    errorProb (1 / 2) (by norm_num) (by norm_num) p p
        (fun i ↦ (hp0 i).le) (fun i ↦ (hp1 i).le)
        (fun i ↦ (hp0 i).le) (fun i ↦ (hp1 i).le)
        (bayesOptimalRule (1 / 2) p p) =
      (1 / 2 : ℝ) * l1MinOverlap
        (prodBernoulliPMF p (fun i ↦ (hp0 i).le) (fun i ↦ (hp1 i).le)).toProbDist
        (prodBernoulliPMF (fun i ↦ compProb (p i))
          (fun i ↦ (compProb_pos_iff.mpr (hp1 i)).le)
          (fun i ↦ (compProb_lt_one_iff.mpr (hp0 i)).le)).toProbDist := by
  rw [errorProb_bayesOptimalRule (by norm_num) (by norm_num) hp0 hp1 hp0 hp1,
    compProb_half, l1MinOverlap_const_mul (by norm_num)]

end Papers.arxiv_2407_16642
