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

public import Papers.arxiv_2407_16642.OptimalError
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Hellinger Affinity Bounds and Aggregate Expert Error Upper Bound

Formalizes the Hellinger affinity bounds for product Bernoulli distributions (`lem:ub-lb-pq`,
`eq:base`, `eq:base'`) and the upper bound on the Bayes-optimal aggregate expert error
probability (`thm:ub`) together with its limiting cases from Kontorovich and Avital
(`arXiv:2407.16642v4`, Section 3 and Section 4.2).

## Main declarations

- `Papers.arxiv_2407_16642.hellingerAffinity`: Hellinger affinity
  $\sum_{x \in \Omega} \sqrt{p(x) q(x)}$ on a finite space $\Omega$.
- `Papers.arxiv_2407_16642.l1MinOverlap_le_hellingerAffinity`: pointwise overlap bound
  $\|p' \wedge q'\|_1 \le \sum_x \sqrt{p'(x) q'(x)}$.
- `Papers.arxiv_2407_16642.hellingerAffinity_prodBernoulliPMF_bounds`: Lemma `lem:ub-lb-pq`,
  bounding the Hellinger affinity between $\mathrm{Ber}(p)$ and $\mathrm{Ber}(q)$ from below
  and above.
- `Papers.arxiv_2407_16642.errorProb_bayesOptimalRule_le` and
  `Papers.arxiv_2407_16642.errorProb_bayesOptimalRule_le_balancedAccuracy`: Theorem `thm:ub`,
  the balanced-accuracy upper bound on $\mathbb{P}(f^{\mathrm{OPT}}(X) \neq Y)$.
- `Papers.arxiv_2407_16642.upperBound_uninformative` and
  `Papers.arxiv_2407_16642.upperBound_perfect_expert`: limiting-case evaluations of the
  upper bound.

## Source correspondence

- `alt2025.tex`, Section 3 (`thm:ub`, lines 599–637) and Section 4.2 (`lem:ub-lb-pq`,
  `eq:base`, `eq:base-sim`, `eq:base'`, `eq:min<sqrt`, lines 943–1174).
-/

public section

namespace Papers.arxiv_2407_16642

open scoped BigOperators
open MeasureTheory ProbabilityTheory

/-- Hellinger affinity $\sum_{x \in \Omega} \sqrt{p(x) q(x)}$ of two real-valued functions on a
finite space $\Omega$. -/
noncomputable def hellingerAffinity {Ω : Type*} [Fintype Ω] (p q : Ω → ℝ) : ℝ :=
  ∑ x : Ω, Real.sqrt (p x * q x)

lemma hellingerAffinity_def {Ω : Type*} [Fintype Ω] (p q : Ω → ℝ) :
    hellingerAffinity p q = ∑ x : Ω, Real.sqrt (p x * q x) := by
  unfold hellingerAffinity
  rfl

lemma hellingerAffinity_apply {Ω : Type*} [Fintype Ω] (p q : Ω → ℝ) :
    hellingerAffinity p q = ∑ x : Ω, Real.sqrt (p x * q x) := by
  unfold hellingerAffinity
  rfl

lemma hellingerAffinity_comm {Ω : Type*} [Fintype Ω] (p q : Ω → ℝ) :
    hellingerAffinity p q = hellingerAffinity q p := by
  simp only [hellingerAffinity_apply, mul_comm]

lemma hellingerAffinity_nonneg {Ω : Type*} [Fintype Ω] (p q : Ω → ℝ) :
    0 ≤ hellingerAffinity p q := by
  rw [hellingerAffinity_apply]
  exact Finset.sum_nonneg fun x _ ↦ Real.sqrt_nonneg _

lemma hellingerAffinity_mul {Ω : Type*} [Fintype Ω] {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (p q : Ω → ℝ) :
    hellingerAffinity (fun x ↦ a * p x) (fun x ↦ b * q x) =
      Real.sqrt (a * b) * hellingerAffinity p q := by
  rw [hellingerAffinity_apply, hellingerAffinity_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hmul : (a * p x) * (b * q x) = (a * b) * (p x * q x) := by ring
  rw [hmul, Real.sqrt_mul (mul_nonneg ha hb)]

private lemma min_le_sqrt_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min a b ≤ Real.sqrt (a * b) := by
  have hmin0 : 0 ≤ min a b := le_min ha hb
  have hsq : (min a b) ^ 2 ≤ a * b := by
    rw [sq]
    exact mul_le_mul (min_le_left a b) (min_le_right a b) hmin0 ha
  calc
    min a b = Real.sqrt ((min a b) ^ 2) := (Real.sqrt_sq hmin0).symm
    _ ≤ Real.sqrt (a * b) := Real.sqrt_le_sqrt hsq

/-- Overlap-to-Hellinger bound (`eq:min<sqrt`): $\|p' \wedge q'\|_1 \le \sum_x \sqrt{p'(x) q'(x)}$
for nonnegative functions $p', q'$. -/
theorem l1MinOverlap_le_hellingerAffinity {Ω : Type*} [Fintype Ω] {p' q' : Ω → ℝ}
    (hp : ∀ x, 0 ≤ p' x) (hq : ∀ x, 0 ≤ q' x) :
    l1MinOverlap p' q' ≤ hellingerAffinity p' q' := by
  rw [l1MinOverlap_apply, hellingerAffinity_apply]
  exact Finset.sum_le_sum fun x _ ↦ min_le_sqrt_mul (hp x) (hq x)

/-- Scalar lower bound (`eq:base'`): for $s, t \in [0, 1]$,
$\sqrt{\frac{1 - (s - t)^2}{2}} \le \sqrt{st} + \sqrt{(1 - s)(1 - t)}$. -/
lemma sqrt_half_one_sub_sq_le_add_sqrt {s t : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.sqrt ((1 - (s - t) ^ 2) / 2) ≤
      Real.sqrt (s * t) + Real.sqrt (compProb s * compProb t) := by
  have hsc : 0 ≤ compProb s := compProb_nonneg_iff.mpr hs1
  have htc : 0 ≤ compProb t := compProb_nonneg_iff.mpr ht1
  have hrhs0 : 0 ≤ Real.sqrt (s * t) + Real.sqrt (compProb s * compProb t) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [Real.sqrt_le_iff]
  refine ⟨hrhs0, ?_⟩
  have hsq :
      (Real.sqrt (s * t) + Real.sqrt (compProb s * compProb t)) ^ 2 =
        s * t + compProb s * compProb t +
          2 * Real.sqrt (s * t) * Real.sqrt (compProb s * compProb t) := by
    calc
      (Real.sqrt (s * t) + Real.sqrt (compProb s * compProb t)) ^ 2
        = (Real.sqrt (s * t)) ^ 2 + (Real.sqrt (compProb s * compProb t)) ^ 2 +
            2 * Real.sqrt (s * t) * Real.sqrt (compProb s * compProb t) := by ring
      _ = s * t + compProb s * compProb t +
            2 * Real.sqrt (s * t) * Real.sqrt (compProb s * compProb t) := by
          rw [Real.sq_sqrt (mul_nonneg hs0 ht0), Real.sq_sqrt (mul_nonneg hsc htc)]
  have hcross : 0 ≤ 2 * Real.sqrt (s * t) * Real.sqrt (compProb s * compProb t) := by
    positivity
  have hdiff :
      s * t + compProb s * compProb t - (1 - (s - t) ^ 2) / 2 =
        (1 - s - t) ^ 2 / 2 := by
    simp only [compProb_apply]
    ring
  have hdiff_nonneg : 0 ≤ (1 - s - t) ^ 2 / 2 := by positivity
  linarith

/-- Scalar upper bound (`eq:base`): for $s, t \in [0, 1]$,
$\sqrt{st} + \sqrt{(1 - s)(1 - t)} \le \sqrt{1 - (s - t)^2}$. -/
lemma add_sqrt_le_sqrt_one_sub_sq {s t : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.sqrt (s * t) + Real.sqrt (compProb s * compProb t) ≤
      Real.sqrt (1 - (s - t) ^ 2) := by
  have hsc : 0 ≤ compProb s := compProb_nonneg_iff.mpr hs1
  have htc : 0 ≤ compProb t := compProb_nonneg_iff.mpr ht1
  set L := 2 * (Real.sqrt (s * t) * Real.sqrt (compProb s * compProb t))
  set R := s - s ^ 2 + t - t ^ 2
  have hL0 : 0 ≤ L := by
    dsimp only [L]
    positivity
  have hR0 : 0 ≤ R := by
    have hs_prod : 0 ≤ s * (1 - s) := mul_nonneg hs0 (sub_nonneg.mpr hs1)
    have ht_prod : 0 ≤ t * (1 - t) := mul_nonneg ht0 (sub_nonneg.mpr ht1)
    dsimp only [R]
    linarith
  have hLsq : L ^ 2 = 4 * (s * t) * (compProb s * compProb t) := by
    calc
      L ^ 2 = 4 * (Real.sqrt (s * t)) ^ 2 * (Real.sqrt (compProb s * compProb t)) ^ 2 := by
            dsimp only [L]
            ring
      _ = 4 * (s * t) * (compProb s * compProb t) := by
            rw [Real.sq_sqrt (mul_nonneg hs0 ht0), Real.sq_sqrt (mul_nonneg hsc htc)]
  have hRsq_sub : R ^ 2 - L ^ 2 = (s - s ^ 2 - t + t ^ 2) ^ 2 := by
    rw [hLsq]
    dsimp only [R]
    simp only [compProb_apply]
    ring
  have hLR : L ≤ R := by
    have hsq_le : L ^ 2 ≤ R ^ 2 := by
      have : 0 ≤ (s - s ^ 2 - t + t ^ 2) ^ 2 := sq_nonneg _
      linarith
    nlinarith
  have hsq_bound :
      (Real.sqrt (s * t) + Real.sqrt (compProb s * compProb t)) ^ 2 ≤ 1 - (s - t) ^ 2 := by
    have hexp :
        (Real.sqrt (s * t) + Real.sqrt (compProb s * compProb t)) ^ 2 =
          s * t + compProb s * compProb t + L := by
      calc
        (Real.sqrt (s * t) + Real.sqrt (compProb s * compProb t)) ^ 2
          = (Real.sqrt (s * t)) ^ 2 + (Real.sqrt (compProb s * compProb t)) ^ 2 + L := by
              dsimp only [L]
              ring
        _ = s * t + compProb s * compProb t + L := by
              rw [Real.sq_sqrt (mul_nonneg hs0 ht0), Real.sq_sqrt (mul_nonneg hsc htc)]
    have hid : 1 - (s - t) ^ 2 = s * t + compProb s * compProb t + R := by
      dsimp only [R]
      simp only [compProb_apply]
      ring
    linarith
  have hrhs0 : 0 ≤ Real.sqrt (1 - (s - t) ^ 2) := Real.sqrt_nonneg _
  have h1st : 0 ≤ 1 - (s - t) ^ 2 := by
    have : 0 ≤ (Real.sqrt (s * t) + Real.sqrt (compProb s * compProb t)) ^ 2 := sq_nonneg _
    linarith
  have hrhs_sq : (Real.sqrt (1 - (s - t) ^ 2)) ^ 2 = 1 - (s - t) ^ 2 := Real.sq_sqrt h1st
  nlinarith

private lemma hellingerAffinity_prodBernoulliPMF_succ {n : ℕ} (p q : Fin (n + 1) → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) :
    hellingerAffinity
        (prodBernoulliPMF p hp0 hp1).toProbDist
        (prodBernoulliPMF q hq0 hq1).toProbDist =
      (Real.sqrt (p 0 * q 0) + Real.sqrt (compProb (p 0) * compProb (q 0))) *
        hellingerAffinity
          (prodBernoulliPMF (Fin.tail p) (fun i ↦ hp0 i.succ) (fun i ↦ hp1 i.succ)).toProbDist
          (prodBernoulliPMF (Fin.tail q) (fun i ↦ hq0 i.succ)
            (fun i ↦ hq1 i.succ)).toProbDist := by
  let P := (prodBernoulliPMF p hp0 hp1).toProbDist
  let Q := (prodBernoulliPMF q hq0 hq1).toProbDist
  let P' := (prodBernoulliPMF (Fin.tail p) (fun i ↦ hp0 i.succ) (fun i ↦ hp1 i.succ)).toProbDist
  let Q' := (prodBernoulliPMF (Fin.tail q) (fun i ↦ hq0 i.succ) (fun i ↦ hq1 i.succ)).toProbDist
  let e : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) :=
    { toFun := fun bx ↦ Fin.cons bx.1 bx.2
      invFun := fun x ↦ (x 0, Fin.tail x)
      left_inv := fun ⟨b, x'⟩ ↦ by simp
      right_inv := fun x ↦ Fin.cons_self_tail x }
  have hP_cons (b : Bool) (x' : Fin n → Bool) :
      P (e (b, x')) = (if b then p 0 else compProb (p 0)) * P' x' := by
    dsimp only [P, P', e]
    rw [prodBernoulliPMF_succ]
    simp
  have hQ_cons (b : Bool) (x' : Fin n → Bool) :
      Q (e (b, x')) = (if b then q 0 else compProb (q 0)) * Q' x' := by
    dsimp only [Q, Q', e]
    rw [prodBernoulliPMF_succ]
    simp
  have hsum_split :
      hellingerAffinity P Q =
        (∑ x' : Fin n → Bool, Real.sqrt (P (e (true, x')) * Q (e (true, x')))) +
          ∑ x' : Fin n → Bool, Real.sqrt (P (e (false, x')) * Q (e (false, x'))) := by
    rw [hellingerAffinity_apply, ← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
  have htrue_sum :
      (∑ x' : Fin n → Bool, Real.sqrt (P (e (true, x')) * Q (e (true, x')))) =
        Real.sqrt (p 0 * q 0) * hellingerAffinity P' Q' := by
    rw [hellingerAffinity_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [hP_cons true x', hQ_cons true x']
    simp only [↓reduceIte]
    have hmul : (p 0 * P' x') * (q 0 * Q' x') = (p 0 * q 0) * (P' x' * Q' x') := by ring
    rw [hmul, Real.sqrt_mul (mul_nonneg (hp0 0) (hq0 0))]
  have hfalse_sum :
      (∑ x' : Fin n → Bool, Real.sqrt (P (e (false, x')) * Q (e (false, x')))) =
        Real.sqrt (compProb (p 0) * compProb (q 0)) * hellingerAffinity P' Q' := by
    rw [hellingerAffinity_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [hP_cons false x', hQ_cons false x']
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hmul :
        (compProb (p 0) * P' x') * (compProb (q 0) * Q' x') =
          (compProb (p 0) * compProb (q 0)) * (P' x' * Q' x') := by ring
    rw [hmul, Real.sqrt_mul
      (mul_nonneg (compProb_nonneg_iff.mpr (hp1 0)) (compProb_nonneg_iff.mpr (hq1 0)))]
  rw [hsum_split, htrue_sum, hfalse_sum, ← add_mul]

/-- Lemma `lem:ub-lb-pq`: for $p, q \in [0, 1]^n$, the Hellinger affinity between
$P = \mathrm{Ber}(p)$ and $Q = \mathrm{Ber}(q)$ satisfies
$\sqrt{\prod_{i=1}^n \frac{1 - (p_i - q_i)^2}{2}} \le \sum_x \sqrt{P(x) Q(x)} \le
\sqrt{\prod_{i=1}^n (1 - (p_i - q_i)^2)}$. -/
theorem hellingerAffinity_prodBernoulliPMF_bounds {n : ℕ} (p q : Fin n → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) :
    Real.sqrt (∏ i : Fin n, (1 - (p i - q i) ^ 2) / 2) ≤
        hellingerAffinity
          (prodBernoulliPMF p hp0 hp1).toProbDist
          (prodBernoulliPMF q hq0 hq1).toProbDist ∧
      hellingerAffinity
          (prodBernoulliPMF p hp0 hp1).toProbDist
          (prodBernoulliPMF q hq0 hq1).toProbDist ≤
        Real.sqrt (∏ i : Fin n, (1 - (p i - q i) ^ 2)) := by
  induction n with
  | zero =>
    constructor
    · rw [hellingerAffinity_apply, Fintype.sum_unique, prodBernoulliPMF_zero,
        prodBernoulliPMF_zero]
      simp
    · rw [hellingerAffinity_apply, Fintype.sum_unique, prodBernoulliPMF_zero,
        prodBernoulliPMF_zero]
      simp
  | succ n ih =>
    obtain ⟨ih_lo, ih_hi⟩ := ih (Fin.tail p) (Fin.tail q)
      (fun i ↦ hp0 i.succ) (fun i ↦ hp1 i.succ)
      (fun i ↦ hq0 i.succ) (fun i ↦ hq1 i.succ)
    have hfactor_nonneg : ∀ i : Fin (n + 1), 0 ≤ 1 - (p i - q i) ^ 2 := by
      intro i
      have hlo : -1 ≤ p i - q i := by linarith [hp0 i, hq1 i]
      have hhi : p i - q i ≤ 1 := by linarith [hp1 i, hq0 i]
      nlinarith
    have hhalf_nonneg : ∀ i : Fin (n + 1), 0 ≤ (1 - (p i - q i) ^ 2) / 2 := fun i ↦
      div_nonneg (hfactor_nonneg i) (by norm_num)
    have hbase_lo := sqrt_half_one_sub_sq_le_add_sqrt (hp0 0) (hp1 0) (hq0 0) (hq1 0)
    have hbase_hi := add_sqrt_le_sqrt_one_sub_sq (hp0 0) (hp1 0) (hq0 0) (hq1 0)
    rw [hellingerAffinity_prodBernoulliPMF_succ p q hp0 hp1 hq0 hq1]
    constructor
    · rw [Fin.prod_univ_succ, Real.sqrt_mul (hhalf_nonneg 0)]
      exact mul_le_mul hbase_lo ih_lo (Real.sqrt_nonneg _)
        (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    · rw [Fin.prod_univ_succ, Real.sqrt_mul (hfactor_nonneg 0)]
      exact mul_le_mul hbase_hi ih_hi (hellingerAffinity_nonneg _ _) (Real.sqrt_nonneg _)

/-- Algebraic identity equating the two forms of the upper bound in `thm:ub`:
$\sqrt{\theta \bar{\theta} \prod_{i=1}^n (\psi_i + \eta_i)(2 - \psi_i - \eta_i)} =
2^n \sqrt{\theta \bar{\theta} \prod_{i=1}^n \pi_i \bar{\pi}_i}$. -/
theorem upperBound_eq_two_pow_mul {n : ℕ} (θ : ℝ) (ψ η : Fin n → ℝ) :
    Real.sqrt (θ * compProb θ * ∏ i : Fin n, (ψ i + η i) * (2 - ψ i - η i)) =
      (2 : ℝ) ^ n *
        Real.sqrt
          (θ * compProb θ *
            ∏ i : Fin n, balancedAccuracy ψ η i * compProb (balancedAccuracy ψ η i)) := by
  have hprod :
      (∏ i : Fin n, (ψ i + η i) * (2 - ψ i - η i)) =
        ((2 : ℝ) ^ n) ^ 2 *
          ∏ i : Fin n, balancedAccuracy ψ η i * compProb (balancedAccuracy ψ η i) := by
    calc
      (∏ i : Fin n, (ψ i + η i) * (2 - ψ i - η i))
        = ∏ i : Fin n,
            (4 : ℝ) * (balancedAccuracy ψ η i * compProb (balancedAccuracy ψ η i)) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [balancedAccuracy_apply, ← four_mul_balancedAccuracy_eq_prod]
          ring
      _ = (∏ _i : Fin n, (4 : ℝ)) *
            ∏ i : Fin n, balancedAccuracy ψ η i * compProb (balancedAccuracy ψ η i) := by
          rw [Finset.prod_mul_distrib]
      _ = ((2 : ℝ) ^ n) ^ 2 *
            ∏ i : Fin n, balancedAccuracy ψ η i * compProb (balancedAccuracy ψ η i) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          have h4 : (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
          rw [h4]
  have hinner :
      θ * compProb θ * ∏ i : Fin n, (ψ i + η i) * (2 - ψ i - η i) =
        ((2 : ℝ) ^ n) ^ 2 *
          (θ * compProb θ *
            ∏ i : Fin n, balancedAccuracy ψ η i * compProb (balancedAccuracy ψ η i)) := by
    rw [hprod]
    ring
  rw [hinner, Real.sqrt_mul (sq_nonneg ((2 : ℝ) ^ n)), Real.sqrt_sq (by positivity)]

/-- Theorem `thm:ub`: under the hypotheses of Theorem `thm:errp`, the Bayes-optimal decision rule
satisfies $\mathbb{P}(f^{\mathrm{OPT}}(X) \neq Y) \le
\sqrt{\theta \bar{\theta} \prod_{i=1}^n (\psi_i + \eta_i)(2 - \psi_i - \eta_i)}$. -/
theorem errorProb_bayesOptimalRule_le {n : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {ψ η : Fin n → ℝ} (hψ0 : ∀ i, 0 < ψ i) (hψ1 : ∀ i, ψ i < 1)
    (hη0 : ∀ i, 0 < η i) (hη1 : ∀ i, η i < 1) :
    errorProb θ hθ0.le hθ1.le ψ η
        (fun i ↦ (hψ0 i).le) (fun i ↦ (hψ1 i).le)
        (fun i ↦ (hη0 i).le) (fun i ↦ (hη1 i).le)
        (bayesOptimalRule θ ψ η) ≤
      Real.sqrt (θ * compProb θ * ∏ i : Fin n, (ψ i + η i) * (2 - ψ i - η i)) := by
  let P := (prodBernoulliPMF ψ (fun i ↦ (hψ0 i).le) (fun i ↦ (hψ1 i).le)).toProbDist
  let q : Fin n → ℝ := fun i ↦ compProb (η i)
  have hq0 : ∀ i, 0 ≤ q i := fun i ↦ (compProb_pos_iff.mpr (hη1 i)).le
  have hq1 : ∀ i, q i ≤ 1 := fun i ↦ (compProb_lt_one_iff.mpr (hη0 i)).le
  let Q := (prodBernoulliPMF q hq0 hq1).toProbDist
  have hθc : 0 ≤ compProb θ := (compProb_pos_iff.mpr hθ1).le
  have hha_bound :=
    (hellingerAffinity_prodBernoulliPMF_bounds ψ q
      (fun i ↦ (hψ0 i).le) (fun i ↦ (hψ1 i).le) hq0 hq1).2
  have hprod_eq :
      (∏ i : Fin n, (1 - (ψ i - q i) ^ 2)) =
        ∏ i : Fin n, (ψ i + η i) * (2 - ψ i - η i) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp only [q]
    rw [← four_mul_balancedAccuracy_mul_compProb, four_mul_balancedAccuracy_eq_prod]
  rw [errorProb_bayesOptimalRule hθ0 hθ1 hψ0 hψ1 hη0 hη1]
  calc
    l1MinOverlap (fun x ↦ θ * P x) (fun x ↦ compProb θ * Q x)
      ≤ hellingerAffinity (fun x ↦ θ * P x) (fun x ↦ compProb θ * Q x) :=
        l1MinOverlap_le_hellingerAffinity
          (fun x ↦ mul_nonneg hθ0.le (PMF.toProbDist_nonneg _ x))
          (fun x ↦ mul_nonneg hθc (PMF.toProbDist_nonneg _ x))
    _ = Real.sqrt (θ * compProb θ) * hellingerAffinity P Q :=
        hellingerAffinity_mul hθ0.le hθc P Q
    _ ≤ Real.sqrt (θ * compProb θ) * Real.sqrt (∏ i : Fin n, (1 - (ψ i - q i) ^ 2)) :=
        mul_le_mul_of_nonneg_left hha_bound (Real.sqrt_nonneg _)
    _ = Real.sqrt (θ * compProb θ) *
          Real.sqrt (∏ i : Fin n, (ψ i + η i) * (2 - ψ i - η i)) := by
        rw [hprod_eq]
    _ = Real.sqrt (θ * compProb θ * ∏ i : Fin n, (ψ i + η i) * (2 - ψ i - η i)) := by
        rw [← Real.sqrt_mul (mul_nonneg hθ0.le hθc)]

/-- Theorem `thm:ub` in balanced-accuracy form:
$\mathbb{P}(f^{\mathrm{OPT}}(X) \neq Y) \le
2^n \sqrt{\theta \bar{\theta} \prod_{i=1}^n \pi_i \bar{\pi}_i}$. -/
theorem errorProb_bayesOptimalRule_le_balancedAccuracy {n : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {ψ η : Fin n → ℝ} (hψ0 : ∀ i, 0 < ψ i) (hψ1 : ∀ i, ψ i < 1)
    (hη0 : ∀ i, 0 < η i) (hη1 : ∀ i, η i < 1) :
    errorProb θ hθ0.le hθ1.le ψ η
        (fun i ↦ (hψ0 i).le) (fun i ↦ (hψ1 i).le)
        (fun i ↦ (hη0 i).le) (fun i ↦ (hη1 i).le)
        (bayesOptimalRule θ ψ η) ≤
      (2 : ℝ) ^ n *
        Real.sqrt
          (θ * compProb θ *
            ∏ i : Fin n, balancedAccuracy ψ η i * compProb (balancedAccuracy ψ η i)) := by
  rw [← upperBound_eq_two_pow_mul]
  exact errorProb_bayesOptimalRule_le hθ0 hθ1 hψ0 hψ1 hη0 hη1

/-- Limiting case of uninformative experts ($\psi_i = \bar{\eta}_i$ for all $i$): the upper bound
in `thm:ub` evaluates to $\sqrt{\theta \bar{\theta}}$. -/
theorem upperBound_uninformative {n : ℕ} (θ : ℝ) {ψ η : Fin n → ℝ}
    (hunif : ∀ i, ψ i = compProb (η i)) :
    Real.sqrt (θ * compProb θ * ∏ i : Fin n, (ψ i + η i) * (2 - ψ i - η i)) =
      Real.sqrt (θ * compProb θ) := by
  have hprod : (∏ i : Fin n, (ψ i + η i) * (2 - ψ i - η i)) = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have hi := hunif i
    simp only [compProb_apply] at hi
    rw [hi]
    ring
  rw [hprod, mul_one]

/-- Limiting case of uninformative experts ($\psi_i = \bar{\eta}_i$ for all $i$) in
balanced-accuracy form. -/
theorem upperBound_balancedAccuracy_uninformative {n : ℕ} (θ : ℝ) {ψ η : Fin n → ℝ}
    (hunif : ∀ i, ψ i = compProb (η i)) :
    (2 : ℝ) ^ n *
      Real.sqrt
        (θ * compProb θ *
          ∏ i : Fin n, balancedAccuracy ψ η i * compProb (balancedAccuracy ψ η i)) =
      Real.sqrt (θ * compProb θ) := by
  rw [← upperBound_eq_two_pow_mul, upperBound_uninformative θ hunif]

/-- Limiting case of at least one perfect or anti-perfect expert ($\pi_i \in \{0, 1\}$ for some
$i$): the upper bound in `thm:ub` evaluates to $0$. -/
theorem upperBound_perfect_expert {n : ℕ} (θ : ℝ) {ψ η : Fin n → ℝ}
    (hperf : ∃ i, balancedAccuracy ψ η i = 0 ∨ balancedAccuracy ψ η i = 1) :
    Real.sqrt (θ * compProb θ * ∏ i : Fin n, (ψ i + η i) * (2 - ψ i - η i)) = 0 := by
  rcases hperf with ⟨i, hi | hi⟩
  · have hzero : (ψ i + η i) * (2 - ψ i - η i) = 0 := by
      rw [← four_mul_balancedAccuracy_eq_prod, ← balancedAccuracy_apply, hi]
      ring
    have hprod : (∏ j : Fin n, (ψ j + η j) * (2 - ψ j - η j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hzero
    rw [hprod, mul_zero, Real.sqrt_zero]
  · have hzero : (ψ i + η i) * (2 - ψ i - η i) = 0 := by
      rw [← four_mul_balancedAccuracy_eq_prod, ← balancedAccuracy_apply, hi, compProb_one]
      ring
    have hprod : (∏ j : Fin n, (ψ j + η j) * (2 - ψ j - η j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hzero
    rw [hprod, mul_zero, Real.sqrt_zero]

/-- Limiting case of at least one perfect or anti-perfect expert ($\pi_i \in \{0, 1\}$ for some
$i$) in balanced-accuracy form. -/
theorem upperBound_balancedAccuracy_perfect_expert {n : ℕ} (θ : ℝ) {ψ η : Fin n → ℝ}
    (hperf : ∃ i, balancedAccuracy ψ η i = 0 ∨ balancedAccuracy ψ η i = 1) :
    (2 : ℝ) ^ n *
      Real.sqrt
        (θ * compProb θ *
          ∏ i : Fin n, balancedAccuracy ψ η i * compProb (balancedAccuracy ψ η i)) = 0 := by
  rw [← upperBound_eq_two_pow_mul, upperBound_perfect_expert θ hperf]

end Papers.arxiv_2407_16642
