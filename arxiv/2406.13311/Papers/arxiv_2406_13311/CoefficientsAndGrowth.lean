module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prachi Prajna Dash, Jugal Kishore Prajapat,
   "Certain subclass of harmonic functions associated with univalent functions",
   arXiv:2406.13311, https://arxiv.org/abs/2406.13311. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.BoundedVariation
public import Papers.arxiv_2406_13311.Defs

import PaperLib.Analysis.UnivalentFunctions.BiUnivalent
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Convex.Combination
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.ExtendFrom

/-!
# Coefficient Bounds, Growth Estimates, Convexity, and Boundary Properties for
# $\Omega_{\mathcal{H}}^0(\lambda)$

This module formalizes Subsections 2.2 and 2.3 (Theorems 2.2–2.7 and Remark 2.2) of Dash and
Prajapat (`arXiv:2406.13311v1`):

- **Subsection 2.2 (`main.tex:189-235`)**:
  - Equation (2.1): power series expansion of $z h'(z) - h(z)$ and $z g'(z) - g(z)$ for
    $f = h + \overline{g} \in \mathcal{H}^0$.
  - Theorem 2.2 (`\label{th2}`): sharp coefficient bounds $|a_n| \le \frac{\lambda}{n - 1}$ and
    $|b_n| \le \frac{\lambda}{n - 1}$ for $f \in \Omega_{\mathcal{H}}^0(\lambda)$ and $n \ge 2$,
    together with the extremal witnesses $f_a(z) = z + \frac{\lambda}{n - 1} z^n$ and
    $f_b(z) = z - \frac{\lambda}{n - 1} \bar z^n$.
  - Theorem 2.3 (`\label{th3}`): sufficient coefficient condition
    $\sum_{n=2}^\infty (n - 1)(|a_n| + |b_n|) < \lambda$ for membership in
    $\Omega_{\mathcal{H}}^0(\lambda)$.
- **Subsection 2.3 (`main.tex:238-343`)**:
  - Theorem 2.4 (`\label{th5}`): growth and distortion inequalities (2.5)–(2.8) for
    $f = h + \overline{g} \in \Omega_{\mathcal{H}}^0(\lambda)$, with sharpness attained by
    $f_3(z) = z + \lambda \eta z^2$ (`harmonicQuadraticWitness`).
  - Theorem 2.5 (`\label{th6}`): convexity of $\Omega_{\mathcal{H}}^0(\lambda)$ and closure under
    finite convex combinations.
  - Theorem 2.6 (`\label{th7}`): sharp Jacobian upper bound
    $J_f(z) \le (1 + 2\lambda |z|)^2$ on `Metric.ball (0 : ℂ) 1`.
  - Theorem 2.7 (`\label{th8}`) and Remark 2.2: Lipschitz continuity on `Metric.ball (0 : ℂ) 1` and
    `Metric.closedBall (0 : ℂ) 1`, rectifiability (bounded variation) of the boundary curve
    $\theta \mapsto f(e^{i\theta})$ on $[0, 2\pi]$, boundary univalence on
    `Metric.closedBall (0 : ℂ) 1` and `Metric.sphere (0 : ℂ) 1` when $\lambda \le 1/2$, and disk
    inclusion / area bounds $f(\mathbb{D}) \subseteq B(0, 3/2) \subseteq B(0, 2)$ and
    $\mathrm{Area}(f(\mathbb{D})) \le 4\pi$.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_13311

open Complex Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal

/-! ### Subsection 2.2: Equation (2.1), Theorem 2.2 (`\label{th2}`), and
Theorem 2.3 (`\label{th3}`) -/

/-- For any function $p : \mathbb{C} \to \mathbb{C}$ complex differentiable on
`Metric.ball (0 : ℂ) 1`, $z p'(z) - p(z)$ has Taylor series
$\sum_{n=0}^\infty (n - 1) a_n z^n$ on `Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_mul_deriv_sub_of_differentiableOn {p : ℂ → ℂ}
    (hp : DifferentiableOn ℂ p (ball 0 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ ((n : ℂ) - 1) * taylorCoeffZero p n * z ^ n)
      (z * deriv p z - p z) := by
  have hd : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * taylorCoeffZero p (n + 1) * z ^ (n + 1))
      (z * deriv p z) := by
    refine ((hasSum_deriv_taylorCoeffZero hp hz).mul_left z).congr_fun fun n ↦ ?_
    rw [pow_succ']
    ring
  have hd0 : HasSum (fun n : ℕ ↦ (n : ℂ) * taylorCoeffZero p n * z ^ n) (z * deriv p z) := by
    refine (hasSum_nat_add_iff' 1).mp ?_
    simpa [Finset.sum_range_one] using hd
  exact (hd0.sub (hasSum_taylorCoeffZero_mul_pow hp hz)).congr_fun fun n ↦ by ring

/-- The $n$-th Taylor coefficient of $z p'(z) - p(z)$ at the origin is $(n - 1) a_n$. -/
theorem taylorCoeffZero_mul_deriv_sub {p : ℂ → ℂ}
    (hp : DifferentiableOn ℂ p (ball 0 1)) (n : ℕ) :
    taylorCoeffZero (fun z ↦ z * deriv p z - p z) n = ((n : ℂ) - 1) * taylorCoeffZero p n :=
  taylorCoeffZero_eq_of_hasSum_on_ball (fun _ hz ↦ hasSum_mul_deriv_sub_of_differentiableOn hp hz) n

/-- Shifted Taylor expansion $\sum_{n=2}^\infty (n - 1) a_n z^n = z p'(z) - p(z)$ on
`Metric.ball (0 : ℂ) 1` whenever $p$ is holomorphic on `Metric.ball (0 : ℂ) 1` and $p(0) = 0$. -/
theorem hasSum_mul_deriv_sub_nat_add_two {p : ℂ → ℂ}
    (hp : DifferentiableOn ℂ p (ball 0 1)) (hp0 : p 0 = 0) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * taylorCoeffZero p (n + 2) * z ^ (n + 2))
      (z * deriv p z - p z) := by
  have hshift := (hasSum_nat_add_iff' 2).mpr (hasSum_mul_deriv_sub_of_differentiableOn hp hz)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, zero_sub,
    taylorCoeffZero_zero, hp0, mul_zero, zero_mul, add_zero, Nat.cast_one, sub_self, sub_zero]
    at hshift
  refine hshift.congr_fun fun n ↦ ?_
  congr 2
  push_cast
  ring

/-- **Equation (2.1) (`main.tex:197-199`, analytic part):**
For $f \in \mathcal{H}^0$, $z h'(z) - h(z) = \sum_{n=2}^\infty (n - 1) a_n z^n$ on
`Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_mul_deriv_sub_harmonicAnalyticPart {f : ℂ → ℂ} (hf : IsNormalizedHarmonicZero f)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦
        ((n + 1 : ℕ) : ℂ) * taylorCoeffZero (harmonicAnalyticPart f) (n + 2) * z ^ (n + 2))
      (z * deriv (harmonicAnalyticPart f) z - harmonicAnalyticPart f z) :=
  hasSum_mul_deriv_sub_nat_add_two
    (differentiableOn_harmonicAnalyticPart hf.isNormalizedHarmonic.harmonicOnNhd)
    hf.isNormalizedHarmonic.isNormalizedAnalytic_harmonicAnalyticPart.map_zero hz

/-- **Equation (2.1) (`main.tex:197-199`, co-analytic part):**
For $f \in \mathcal{H}^0$, $z g'(z) - g(z) = \sum_{n=2}^\infty (n - 1) b_n z^n$ on
`Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_mul_deriv_sub_harmonicCoanalyticPart {f : ℂ → ℂ} (hf : IsNormalizedHarmonicZero f)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦
        ((n + 1 : ℕ) : ℂ) * taylorCoeffZero (harmonicCoanalyticPart f) (n + 2) * z ^ (n + 2))
      (z * deriv (harmonicCoanalyticPart f) z - harmonicCoanalyticPart f z) :=
  hasSum_mul_deriv_sub_nat_add_two
    (differentiableOn_harmonicCoanalyticPart hf.isNormalizedHarmonic.harmonicOnNhd)
    (harmonicCoanalyticPart_zero f) hz

private lemma norm_taylorCoeffZero_le_div_of_norm_sub_mul_deriv_le {p : ℂ → ℂ} {lam : ℝ}
    (hlam : 0 ≤ lam) (hp : DifferentiableOn ℂ p (ball 0 1))
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖p z - z * deriv p z‖ ≤ lam)
    {n : ℕ} (hn : 2 ≤ n) :
    ‖taylorCoeffZero p n‖ ≤ lam / ((n : ℝ) - 1) := by
  have hq : DifferentiableOn ℂ (fun z ↦ z * deriv p z - p z) (ball 0 1) :=
    (differentiableOn_id.mul (hp.deriv isOpen_ball)).sub hp
  have hca := norm_taylorCoeffZero_le_of_norm_le hq hlam
    (fun z hz ↦ by rw [norm_sub_rev]; exact hbound z hz) n
  rw [taylorCoeffZero_mul_deriv_sub hp n, norm_mul] at hca
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have hnorm_n : ‖((n : ℂ) - 1)‖ = (n : ℝ) - 1 := by
    have hcast : ((n : ℂ) - 1) = (((n : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, norm_real, Real.norm_of_nonneg hn1_pos.le]
  rw [hnorm_n] at hca
  exact (le_div_iff₀' hn1_pos).mpr hca

/-- **Theorem 2.2 (`\label{th2}`, analytic coefficient bound, `main.tex:190-210`):**
For any $f \in \Omega_{\mathcal{H}}^0(\lambda)$ and $n \ge 2$,
$|a_n| \le \frac{\lambda}{n - 1}$. -/
theorem norm_taylorCoeffZero_harmonicAnalyticPart_le {lam : ℝ} {f : ℂ → ℂ}
    (hf : InOmegaHarmonicZero lam f) {n : ℕ} (hn : 2 ≤ n) :
    ‖taylorCoeffZero (harmonicAnalyticPart f) n‖ ≤ lam / ((n : ℝ) - 1) := by
  rw [inOmegaHarmonicZero_iff] at hf
  refine norm_taylorCoeffZero_le_div_of_norm_sub_mul_deriv_le hf.1.le
    (differentiableOn_harmonicAnalyticPart hf.2.1.isNormalizedHarmonic.harmonicOnNhd)
    (fun z hz ↦ ?_) hn
  have h := hf.2.2 z hz
  have hnn := norm_nonneg (harmonicCoanalyticPart f z - z * deriv (harmonicCoanalyticPart f) z)
  linarith

/-- **Theorem 2.2 (`\label{th2}`, co-analytic coefficient bound, `main.tex:190-210`):**
For any $f \in \Omega_{\mathcal{H}}^0(\lambda)$ and $n \ge 2$,
$|b_n| \le \frac{\lambda}{n - 1}$. -/
theorem norm_taylorCoeffZero_harmonicCoanalyticPart_le {lam : ℝ} {f : ℂ → ℂ}
    (hf : InOmegaHarmonicZero lam f) {n : ℕ} (hn : 2 ≤ n) :
    ‖taylorCoeffZero (harmonicCoanalyticPart f) n‖ ≤ lam / ((n : ℝ) - 1) := by
  rw [inOmegaHarmonicZero_iff] at hf
  refine norm_taylorCoeffZero_le_div_of_norm_sub_mul_deriv_le hf.1.le
    (differentiableOn_harmonicCoanalyticPart hf.2.1.isNormalizedHarmonic.harmonicOnNhd)
    (fun z hz ↦ ?_) hn
  have h := hf.2.2 z hz
  have hnn := norm_nonneg (harmonicAnalyticPart f z - z * deriv (harmonicAnalyticPart f) z)
  linarith

/-- **Theorem 2.2 (`\label{th2}`, combined coefficient bounds, `main.tex:190-210`):**
For any $f \in \Omega_{\mathcal{H}}^0(\lambda)$ and $n \ge 2$, both
$|a_n| \le \frac{\lambda}{n - 1}$ and $|b_n| \le \frac{\lambda}{n - 1}$ hold. -/
theorem norm_taylorCoeffZero_harmonicParts_le_of_inOmegaHarmonicZero {lam : ℝ} {f : ℂ → ℂ}
    (hf : InOmegaHarmonicZero lam f) {n : ℕ} (hn : 2 ≤ n) :
    ‖taylorCoeffZero (harmonicAnalyticPart f) n‖ ≤ lam / ((n : ℝ) - 1) ∧
      ‖taylorCoeffZero (harmonicCoanalyticPart f) n‖ ≤ lam / ((n : ℝ) - 1) :=
  ⟨norm_taylorCoeffZero_harmonicAnalyticPart_le hf hn,
    norm_taylorCoeffZero_harmonicCoanalyticPart_le hf hn⟩

/-- Analytic coefficient extremal function $f_a(z) = z + \frac{\lambda}{n - 1} z^n$ from the proof
of Theorem 2.2 (`main.tex:211-213`). -/
def analyticCoeffWitness (lam : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  z + ((lam / ((n : ℝ) - 1) : ℝ) : ℂ) * z ^ n

theorem analyticCoeffWitness_def (lam : ℝ) (n : ℕ) :
    analyticCoeffWitness lam n = fun z ↦ z + ((lam / ((n : ℝ) - 1) : ℝ) : ℂ) * z ^ n := by rfl

@[simp, grind =]
theorem analyticCoeffWitness_apply (lam : ℝ) (n : ℕ) (z : ℂ) :
    analyticCoeffWitness lam n z = z + ((lam / ((n : ℝ) - 1) : ℝ) : ℂ) * z ^ n := by rfl

/-- Co-analytic coefficient extremal function $f_b(z) = z - \frac{\lambda}{n - 1} \bar z^n$ from
the proof of Theorem 2.2 (`main.tex:213-215`). -/
def coanalyticCoeffWitness (lam : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  z - ((lam / ((n : ℝ) - 1) : ℝ) : ℂ) * (conj z) ^ n

theorem coanalyticCoeffWitness_def (lam : ℝ) (n : ℕ) :
    coanalyticCoeffWitness lam n =
      fun z ↦ z - ((lam / ((n : ℝ) - 1) : ℝ) : ℂ) * (conj z) ^ n := by rfl

@[simp, grind =]
theorem coanalyticCoeffWitness_apply (lam : ℝ) (n : ℕ) (z : ℂ) :
    coanalyticCoeffWitness lam n z =
      z - ((lam / ((n : ℝ) - 1) : ℝ) : ℂ) * (conj z) ^ n := by rfl

private lemma taylorCoeffZero_const_mul_pow (c : ℂ) (m k : ℕ) :
    taylorCoeffZero (fun z : ℂ ↦ c * z ^ m) k = if k = m then c else 0 := by
  refine taylorCoeffZero_eq_of_hasSum_on_ball
    (f := fun z : ℂ ↦ c * z ^ m) (a := fun j ↦ if j = m then c else 0) (fun z _ ↦ ?_) k
  refine (hasSum_ite_eq m (c * z ^ m)).congr_fun fun j ↦ ?_
  split_ifs with h <;> simp [h]

private lemma taylorCoeffZero_id_add_const_mul_pow (c : ℂ) {n : ℕ} (hn : 2 ≤ n) :
    taylorCoeffZero (fun z : ℂ ↦ z + c * z ^ n) n = c := by
  have hn1 : n ≠ 1 := by omega
  have htc := taylorCoeffZero_eq_of_hasSum_on_ball
    (f := fun z : ℂ ↦ z + c * z ^ n)
    (a := fun k ↦ (if k = 1 then (1 : ℂ) else 0) + (if k = n then c else 0))
    (fun z _ ↦ by
      have h1 : HasSum (fun k : ℕ ↦ (if k = 1 then (1 : ℂ) else 0) * z ^ k) z :=
        (hasSum_ite_eq 1 z).congr_fun fun k ↦ by split_ifs with h <;> simp [h]
      have h2 : HasSum (fun k : ℕ ↦ (if k = n then c else 0) * z ^ k) (c * z ^ n) :=
        (hasSum_ite_eq n (c * z ^ n)).congr_fun fun k ↦ by split_ifs with h <;> simp [h]
      exact (h1.add h2).congr_fun fun k ↦ add_mul _ _ _) n
  simpa [hn1] using htc

/-- **Theorem 2.2 (`\label{th2}`, membership of $f_a$, `main.tex:211-213`):**
For $\lambda > 0$ and $n \ge 2$, $f_a(z) = z + \frac{\lambda}{n - 1} z^n$ belongs to
$\Omega_{\mathcal{H}}^0(\lambda)$. -/
theorem inOmegaHarmonicZero_analyticCoeffWitness {lam : ℝ} (hlam : 0 < lam) {n : ℕ}
    (hn : 2 ≤ n) :
    InOmegaHarmonicZero lam (analyticCoeffWitness lam n) := by
  set c : ℂ := ((lam / ((n : ℝ) - 1) : ℝ) : ℂ)
  have hfn : analyticCoeffWitness lam n =
      fun z ↦ (z + c * z ^ n) + conj ((fun _ : ℂ ↦ (0 : ℂ)) z) := by
    ext z; simp [analyticCoeffWitness_apply, c]
  have hd (z : ℂ) : HasDerivAt (fun w : ℂ ↦ w + c * w ^ n)
      (1 + c * (n : ℂ) * z ^ (n - 1)) z := by
    refine ((hasDerivAt_id z).add ((hasDerivAt_pow n z).const_mul c)).congr_deriv ?_
    ring
  have hhD : DifferentiableOn ℂ (fun w : ℂ ↦ w + c * w ^ n) (ball 0 1) :=
    fun z _ ↦ (hd z).differentiableAt.differentiableWithinAt
  rw [hfn, inOmegaHarmonicZero_add_conj_iff hhD (differentiableOn_const (0 : ℂ)) rfl]
  have hn0 : n ≠ 0 := by omega
  have hn1 : n - 1 ≠ 0 := by omega
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  refine ⟨hlam, isNormalizedAnalytic_iff.mpr ⟨hhD, by simp [zero_pow hn0], ?_⟩,
    by simp, fun z hz ↦ ?_⟩
  · rw [(hd 0).deriv, zero_pow hn1, mul_zero, add_zero]
  · rw [(hd z).deriv, deriv_const z (0 : ℂ)]
    have hpow : z * z ^ (n - 1) = z ^ n := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hsub : z + c * z ^ n - z * (1 + c * (n : ℂ) * z ^ (n - 1)) =
        -(c * ((n : ℂ) - 1)) * z ^ n := by
      calc
        z + c * z ^ n - z * (1 + c * (n : ℂ) * z ^ (n - 1))
            = c * z ^ n - c * (n : ℂ) * (z * z ^ (n - 1)) := by ring
        _ = c * z ^ n - c * (n : ℂ) * z ^ n := by rw [hpow]
        _ = -(c * ((n : ℂ) - 1)) * z ^ n := by ring
    have hcn : c * ((n : ℂ) - 1) = (lam : ℂ) := by
      dsimp only [c]
      have hcast : ((n : ℂ) - 1) = (((n : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, ← ofReal_mul, div_mul_cancel₀ _ hn1_pos.ne']
    rw [hsub, hcn, mul_zero, sub_zero, norm_zero, sub_zero, norm_mul, norm_neg, norm_real,
      Real.norm_of_nonneg hlam.le, norm_pow]
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hpow_lt : ‖z‖ ^ n < 1 := pow_lt_one₀ (norm_nonneg z) hz1 hn0
    nlinarith

/-- **Theorem 2.2 (`\label{th2}`, sharpness of $|a_n|$, `main.tex:211-213`):**
For $\lambda > 0$ and $n \ge 2$, the $n$-th analytic Taylor coefficient of
$f_a = \text{analyticCoeffWitness } \lambda\; n$ has modulus $\frac{\lambda}{n - 1}$. -/
theorem norm_taylorCoeffZero_harmonicAnalyticPart_analyticCoeffWitness {lam : ℝ}
    (hlam : 0 < lam) {n : ℕ} (hn : 2 ≤ n) :
    ‖taylorCoeffZero (harmonicAnalyticPart (analyticCoeffWitness lam n)) n‖ =
      lam / ((n : ℝ) - 1) := by
  set c : ℂ := ((lam / ((n : ℝ) - 1) : ℝ) : ℂ)
  have hhD : DifferentiableOn ℂ (fun w : ℂ ↦ w + c * w ^ n) (ball 0 1) :=
    differentiableOn_id.add ((differentiableOn_pow n).const_mul c)
  have heq : EqOn (harmonicAnalyticPart (analyticCoeffWitness lam n))
      (fun w : ℂ ↦ w + c * w ^ n) (ball 0 1) :=
    fun z hz ↦ harmonicAnalyticPart_eq_of_add_conj hhD (differentiableOn_const (0 : ℂ)) rfl
      (fun w _ ↦ by simp [analyticCoeffWitness_apply, c]) hz
  rw [taylorCoeffZero_congr_ball heq, taylorCoeffZero_id_add_const_mul_pow c hn]
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  dsimp only [c]
  rw [norm_real, Real.norm_of_nonneg (div_nonneg hlam.le hn1_pos.le)]

/-- **Theorem 2.2 (`\label{th2}`, membership of $f_b$, `main.tex:213-215`):**
For $\lambda > 0$ and $n \ge 2$, $f_b(z) = z - \frac{\lambda}{n - 1} \bar z^n$ belongs to
$\Omega_{\mathcal{H}}^0(\lambda)$. -/
theorem inOmegaHarmonicZero_coanalyticCoeffWitness {lam : ℝ} (hlam : 0 < lam) {n : ℕ}
    (hn : 2 ≤ n) :
    InOmegaHarmonicZero lam (coanalyticCoeffWitness lam n) := by
  set c : ℂ := ((lam / ((n : ℝ) - 1) : ℝ) : ℂ)
  have hfn : coanalyticCoeffWitness lam n =
      fun z ↦ id z + conj (-c * z ^ n) := by
    ext z
    simp [coanalyticCoeffWitness_apply, c, sub_eq_add_neg]
  have hd (z : ℂ) : HasDerivAt (fun w : ℂ ↦ -c * w ^ n)
      (-c * (n : ℂ) * z ^ (n - 1)) z := by
    refine ((hasDerivAt_pow n z).const_mul (-c)).congr_deriv ?_
    ring
  have hgD : DifferentiableOn ℂ (fun w : ℂ ↦ -c * w ^ n) (ball 0 1) :=
    fun z _ ↦ (hd z).differentiableAt.differentiableWithinAt
  have hn0 : n ≠ 0 := by omega
  have hn1 : n - 1 ≠ 0 := by omega
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  rw [hfn, inOmegaHarmonicZero_add_conj_iff differentiableOn_id hgD (by simp [zero_pow hn0])]
  refine ⟨hlam, isNormalizedAnalytic_id, ?_, fun z hz ↦ ?_⟩
  · rw [(hd 0).deriv, zero_pow hn1, mul_zero]
  · rw [(hd z).deriv, deriv_id z]
    have hpow : z * z ^ (n - 1) = z ^ n := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hsub : -c * z ^ n - z * (-c * (n : ℂ) * z ^ (n - 1)) =
        (c * ((n : ℂ) - 1)) * z ^ n := by
      calc
        -c * z ^ n - z * (-c * (n : ℂ) * z ^ (n - 1))
            = -c * z ^ n + c * (n : ℂ) * (z * z ^ (n - 1)) := by ring
        _ = -c * z ^ n + c * (n : ℂ) * z ^ n := by rw [hpow]
        _ = (c * ((n : ℂ) - 1)) * z ^ n := by ring
    have hcn : c * ((n : ℂ) - 1) = (lam : ℂ) := by
      dsimp only [c]
      have hcast : ((n : ℂ) - 1) = (((n : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, ← ofReal_mul, div_mul_cancel₀ _ hn1_pos.ne']
    rw [id_eq, mul_one, sub_self, norm_zero, hsub, hcn, norm_mul, norm_real,
      Real.norm_of_nonneg hlam.le, norm_pow]
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hpow_lt : ‖z‖ ^ n < 1 := pow_lt_one₀ (norm_nonneg z) hz1 hn0
    nlinarith

/-- **Theorem 2.2 (`\label{th2}`, sharpness of $|b_n|$, `main.tex:213-215`):**
For $\lambda > 0$ and $n \ge 2$, the $n$-th co-analytic Taylor coefficient of
$f_b = \text{coanalyticCoeffWitness } \lambda\; n$ has modulus $\frac{\lambda}{n - 1}$. -/
theorem norm_taylorCoeffZero_harmonicCoanalyticPart_coanalyticCoeffWitness {lam : ℝ}
    (hlam : 0 < lam) {n : ℕ} (hn : 2 ≤ n) :
    ‖taylorCoeffZero (harmonicCoanalyticPart (coanalyticCoeffWitness lam n)) n‖ =
      lam / ((n : ℝ) - 1) := by
  set c : ℂ := ((lam / ((n : ℝ) - 1) : ℝ) : ℂ)
  have hn0 : n ≠ 0 := by omega
  have hgD : DifferentiableOn ℂ (fun w : ℂ ↦ -c * w ^ n) (ball 0 1) :=
    (differentiableOn_pow n).const_mul (-c)
  have heq : EqOn (harmonicCoanalyticPart (coanalyticCoeffWitness lam n))
      (fun w : ℂ ↦ -c * w ^ n) (ball 0 1) :=
    fun z hz ↦ harmonicCoanalyticPart_eq_of_add_conj differentiableOn_id hgD
      (by simp [zero_pow hn0])
      (fun w _ ↦ by simp [coanalyticCoeffWitness_apply, c, sub_eq_add_neg]) hz
  rw [taylorCoeffZero_congr_ball heq, taylorCoeffZero_const_mul_pow (-c) n n]
  simp only [↓reduceIte]
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  dsimp only [c]
  rw [norm_neg, norm_real, Real.norm_of_nonneg (div_nonneg hlam.le hn1_pos.le)]

private lemma norm_sub_mul_deriv_le_tsum {p : ℂ → ℂ}
    (hp : DifferentiableOn ℂ p (ball 0 1)) (hp0 : p 0 = 0)
    (hsum : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero p (n + 2)‖))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖p z - z * deriv p z‖ ≤
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero p (n + 2)‖ := by
  have hps := hasSum_mul_deriv_sub_nat_add_two hp hp0 hz
  have hz_le : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
  have hterm_le (n : ℕ) :
      ‖((n + 1 : ℕ) : ℂ) * taylorCoeffZero p (n + 2) * z ^ (n + 2)‖ ≤
        ((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero p (n + 2)‖ := by
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg z) hz_le)
  rw [norm_sub_rev, ← hps.tsum_eq]
  exact (norm_tsum_le_tsum_norm (hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le)).trans
    (hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le |>.tsum_le_tsum hterm_le hsum)

/-- **Theorem 2.3 (`\label{th3}`, canonical-part form, `main.tex:220-234`):**
If $f \in \mathcal{H}^0$ and
$\sum_{n=2}^\infty (n - 1)(|a_n| + |b_n|) < \lambda$, then
$f \in \Omega_{\mathcal{H}}^0(\lambda)$. -/
theorem inOmegaHarmonicZero_of_tsum_norm_taylorCoeffZero_lt {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsNormalizedHarmonicZero f)
    (hsum : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) *
      (‖taylorCoeffZero (harmonicAnalyticPart f) (n + 2)‖ +
        ‖taylorCoeffZero (harmonicCoanalyticPart f) (n + 2)‖)))
    (hlt : (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) *
      (‖taylorCoeffZero (harmonicAnalyticPart f) (n + 2)‖ +
        ‖taylorCoeffZero (harmonicCoanalyticPart f) (n + 2)‖)) < lam) :
    InOmegaHarmonicZero lam f := by
  have hnn : ∀ n : ℕ, 0 ≤ ((n + 1 : ℕ) : ℝ) *
      (‖taylorCoeffZero (harmonicAnalyticPart f) (n + 2)‖ +
        ‖taylorCoeffZero (harmonicCoanalyticPart f) (n + 2)‖) := fun _ ↦ by positivity
  have hlam : 0 < lam := (tsum_nonneg hnn).trans_lt hlt
  have hsum_a : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) *
      ‖taylorCoeffZero (harmonicAnalyticPart f) (n + 2)‖) :=
    hsum.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ by
      nlinarith [norm_nonneg (taylorCoeffZero (harmonicCoanalyticPart f) (n + 2))]
  have hsum_b : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) *
      ‖taylorCoeffZero (harmonicCoanalyticPart f) (n + 2)‖) :=
    hsum.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ by
      nlinarith [norm_nonneg (taylorCoeffZero (harmonicAnalyticPart f) (n + 2))]
  rw [inOmegaHarmonicZero_iff]
  refine ⟨hlam, hf, fun z hz ↦ ?_⟩
  have ha := norm_sub_mul_deriv_le_tsum
    (differentiableOn_harmonicAnalyticPart hf.isNormalizedHarmonic.harmonicOnNhd)
    hf.isNormalizedHarmonic.isNormalizedAnalytic_harmonicAnalyticPart.map_zero hsum_a hz
  have hb := norm_sub_mul_deriv_le_tsum
    (differentiableOn_harmonicCoanalyticPart hf.isNormalizedHarmonic.harmonicOnNhd)
    (harmonicCoanalyticPart_zero f) hsum_b hz
  have hadd : (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) *
        ‖taylorCoeffZero (harmonicAnalyticPart f) (n + 2)‖) +
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) *
        ‖taylorCoeffZero (harmonicCoanalyticPart f) (n + 2)‖) =
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) *
        (‖taylorCoeffZero (harmonicAnalyticPart f) (n + 2)‖ +
          ‖taylorCoeffZero (harmonicCoanalyticPart f) (n + 2)‖) := by
    rw [← hsum_a.tsum_add hsum_b]
    congr 1 with n
    ring
  linarith

/-- **Theorem 2.3 (`\label{th3}`, decomposed $h + \overline{g}$ form, `main.tex:220-234`):**
For $h \in \mathcal{A}$ and $g$ holomorphic on `Metric.ball (0 : ℂ) 1` with $g(0) = g'(0) = 0$, if
$\sum_{n=2}^\infty (n - 1)(|a_n| + |b_n|) < \lambda$, then
$h + \overline{g} \in \Omega_{\mathcal{H}}^0(\lambda)$. -/
theorem inOmegaHarmonicZero_add_conj_of_tsum_norm_taylorCoeffZero_lt {lam : ℝ} {h g : ℂ → ℂ}
    (hh : IsNormalizedAnalytic h) (hg : DifferentiableOn ℂ g (ball 0 1))
    (hg0 : g 0 = 0) (hdg0 : deriv g 0 = 0)
    (hsum : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) *
      (‖taylorCoeffZero h (n + 2)‖ + ‖taylorCoeffZero g (n + 2)‖)))
    (hlt : (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) *
      (‖taylorCoeffZero h (n + 2)‖ + ‖taylorCoeffZero g (n + 2)‖)) < lam) :
    InOmegaHarmonicZero lam (fun z ↦ h z + conj (g z)) := by
  have heq_h : EqOn (harmonicAnalyticPart (fun z ↦ h z + conj (g z))) h (ball 0 1) :=
    fun z hz ↦ harmonicAnalyticPart_eq_of_add_conj hh.differentiableOn hg hg0 (fun _ _ ↦ rfl) hz
  have heq_g : EqOn (harmonicCoanalyticPart (fun z ↦ h z + conj (g z))) g (ball 0 1) :=
    fun z hz ↦ harmonicCoanalyticPart_eq_of_add_conj hh.differentiableOn hg hg0 (fun _ _ ↦ rfl) hz
  have htc_h (n : ℕ) :
      taylorCoeffZero (harmonicAnalyticPart (fun z ↦ h z + conj (g z))) n = taylorCoeffZero h n :=
    taylorCoeffZero_congr_ball heq_h n
  have htc_g (n : ℕ) :
      taylorCoeffZero (harmonicCoanalyticPart (fun z ↦ h z + conj (g z))) n = taylorCoeffZero g n :=
    taylorCoeffZero_congr_ball heq_g n
  apply inOmegaHarmonicZero_of_tsum_norm_taylorCoeffZero_lt
  · exact (isNormalizedHarmonicZero_add_conj_iff hh.differentiableOn hg hg0).mpr ⟨hh, hdg0⟩
  · simpa only [htc_h, htc_g] using hsum
  · simpa only [htc_h, htc_g] using hlt

/-! ### Subsection 2.3: Theorem 2.4 (`\label{th5}`), Theorem 2.5 (`\label{th6}`),
Theorem 2.6 (`\label{th7}`), Theorem 2.7 (`\label{th8}`), and Remark 2.2 -/

private lemma norm_sub_self_and_deriv_sub_one_le_of_inOmegaAnalytic {lam : ℝ} {F : ℂ → ℂ}
    (hF : InOmegaAnalytic lam F) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖F z - z‖ ≤ lam * ‖z‖ ^ 2 ∧ ‖deriv F z - 1‖ ≤ 2 * lam * ‖z‖ := by
  rw [inOmegaAnalytic_iff] at hF
  have hFD := hF.2.1.differentiableOn
  have hF0 := hF.2.1.map_zero
  have hdF0 := hF.2.1.deriv_zero
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  set q : ℂ → ℂ := dslope F 0
  have hqD : DifferentiableOn ℂ q (ball 0 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds h0_mem)).mpr hFD
  have hq0 : q 0 = 1 := by simp [q, dslope_same, hdF0]
  have hFq (w : ℂ) : F w = w * q w := by
    have h := sub_smul_dslope F 0 w
    simpa [q, hF0] using h.symm
  have hdF {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : deriv F w = q w + w * deriv q w := by
    have hq_at := (hqD.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have hmul := (hasDerivAt_id w).mul hq_at
    rw [one_mul] at hmul
    have hF_eq : F = fun u ↦ u * q u := funext hFq
    rw [hF_eq]
    exact hmul.deriv
  have hq'D : DifferentiableOn ℂ (deriv q) (ball 0 1) := hqD.deriv isOpen_ball
  have hq'_bound {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : ‖deriv q w‖ ≤ lam := by
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hle_r : ∀ r ∈ Ioo ‖w‖ 1, ‖deriv q w‖ ≤ lam / r ^ 2 := fun r hr ↦ by
      have hr_pos : 0 < r := (norm_nonneg w).trans_lt hr.1
      have hdc : DiffContOnCl ℂ (deriv q) (ball 0 r) :=
        ⟨hq'D.mono (ball_subset_ball hr.2.le), by
          rw [closure_ball (0 : ℂ) hr_pos.ne']
          exact (hq'D.mono (closedBall_subset_ball hr.2)).continuousOn⟩
      refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc
        (fun u hu ↦ ?_) (subset_closure (mem_ball_zero_iff.mpr hr.1))
      rw [frontier_ball (0 : ℂ) hr_pos.ne', mem_sphere_zero_iff_norm] at hu
      have hu_mem : u ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hu.symm ▸ hr.2)
      have hineq := (hF.2.2 u hu_mem).le
      have hdiff : F u - u * deriv F u = -(u ^ 2 * deriv q u) := by
        rw [hdF hu_mem, hFq u]; ring
      rw [hdiff, norm_neg, norm_mul, norm_pow, hu] at hineq
      exact (le_div_iff₀' (pow_pos hr_pos 2)).mpr hineq
    have hcont : ContinuousAt (fun r : ℝ ↦ lam / r ^ 2) 1 :=
      ContinuousAt.div continuousAt_const (continuousAt_id.pow 2) (by norm_num)
    have htend : Tendsto (fun r : ℝ ↦ lam / r ^ 2) (𝓝[<] 1) (𝓝 (lam / 1 ^ 2)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hlim := ge_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsLT hw1) hle_r)
    simpa using hlim
  have hq_sub : ‖q z - 1‖ ≤ lam * ‖z‖ := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun w hw ↦ hqD.differentiableAt (isOpen_ball.mem_nhds hw))
      (fun w hw ↦ hq'_bound hw) (convex_ball 0 1) h0_mem hz
    simpa [hq0] using h
  refine ⟨?_, ?_⟩
  · have hrew : F z - z = z * (q z - 1) := by rw [hFq z]; ring
    rw [hrew, norm_mul]
    calc
      ‖z‖ * ‖q z - 1‖ ≤ ‖z‖ * (lam * ‖z‖) :=
        mul_le_mul_of_nonneg_left hq_sub (norm_nonneg z)
      _ = lam * ‖z‖ ^ 2 := by ring
  · have hrew : deriv F z - 1 = (q z - 1) + z * deriv q z := by rw [hdF hz]; ring
    rw [hrew]
    calc
      ‖(q z - 1) + z * deriv q z‖ ≤ ‖q z - 1‖ + ‖z * deriv q z‖ := norm_add_le _ _
      _ = ‖q z - 1‖ + ‖z‖ * ‖deriv q z‖ := by rw [norm_mul]
      _ ≤ lam * ‖z‖ + ‖z‖ * lam :=
          add_le_add hq_sub (mul_le_mul_of_nonneg_left (hq'_bound hz) (norm_nonneg z))
      _ = 2 * lam * ‖z‖ := by ring

private lemma exists_unit_norm_add_mul_eq (u v : ℂ) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ‖u + ζ * v‖ = ‖u‖ + ‖v‖ := by
  by_cases hv : v = 0
  · exact ⟨1, norm_one, by simp [hv]⟩
  · by_cases hu : u = 0
    · exact ⟨1, norm_one, by simp [hu]⟩
    · set ζ : ℂ := (u / (‖u‖ : ℂ)) * ((‖v‖ : ℂ) / v)
      have hnorm_u : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hnorm_v : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hζ : ‖ζ‖ = 1 := by
        simp only [ζ, norm_mul, norm_div, norm_real, Real.norm_of_nonneg hnorm_u.le,
          Real.norm_of_nonneg hnorm_v.le, div_self hnorm_u.ne', div_self hnorm_v.ne', mul_one]
      have hζv : u + ζ * v = (u / (‖u‖ : ℂ)) * ((‖u‖ : ℂ) + (‖v‖ : ℂ)) := by
        dsimp only [ζ]
        have hu_eq : u = (u / (‖u‖ : ℂ)) * (‖u‖ : ℂ) :=
          (div_mul_cancel₀ u (ofReal_ne_zero.mpr hnorm_u.ne')).symm
        have hv_eq : ((‖v‖ : ℂ) / v) * v = (‖v‖ : ℂ) := div_mul_cancel₀ _ hv
        calc
          u + u / (‖u‖ : ℂ) * ((‖v‖ : ℂ) / v) * v
              = u + (u / (‖u‖ : ℂ)) * (((‖v‖ : ℂ) / v) * v) := by ring
          _ = (u / (‖u‖ : ℂ)) * (‖u‖ : ℂ) + (u / (‖u‖ : ℂ)) * (‖v‖ : ℂ) := by
              rw [hv_eq, ← hu_eq]
          _ = (u / (‖u‖ : ℂ)) * ((‖u‖ : ℂ) + (‖v‖ : ℂ)) := by ring
      refine ⟨ζ, hζ, ?_⟩
      rw [hζv, norm_mul, norm_div, norm_real, Real.norm_of_nonneg hnorm_u.le,
        div_self hnorm_u.ne', one_mul, ← ofReal_add, norm_real,
        Real.norm_of_nonneg (by positivity)]

/-- Sharp joint deviation bound for the canonical analytic and co-analytic parts of
$f \in \Omega_{\mathcal{H}}^0(\lambda)$:
$\|h(z) - z\| + \|g(z)\| \le \lambda \|z\|^2$ and
$\|h'(z) - 1\| + \|g'(z)\| \le 2\lambda \|z\|$ on `Metric.ball (0 : ℂ) 1`. -/
theorem norm_harmonicParts_sub_le_of_inOmegaHarmonicZero {lam : ℝ} {f : ℂ → ℂ}
    (hf : InOmegaHarmonicZero lam f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖harmonicAnalyticPart f z - z‖ + ‖harmonicCoanalyticPart f z‖ ≤ lam * ‖z‖ ^ 2 ∧
      ‖deriv (harmonicAnalyticPart f) z - 1‖ + ‖deriv (harmonicCoanalyticPart f) z‖ ≤
        2 * lam * ‖z‖ := by
  set h := harmonicAnalyticPart f
  set g := harmonicCoanalyticPart f
  have hharm := (inOmegaHarmonicZero_iff.mp hf).2.1.isNormalizedHarmonic.harmonicOnNhd
  have hhD := differentiableOn_harmonicAnalyticPart hharm
  have hgD := differentiableOn_harmonicCoanalyticPart hharm
  have hslice :=
    (inOmegaHarmonicZero_iff_forall_analyticSlice_inOmegaAnalytic hharm
      (inOmegaHarmonicZero_iff.mp hf).2.1.isNormalizedHarmonic.map_zero).mp hf
  have hd_slice (ζ : ℂ) : deriv (analyticSlice h g ζ) z = deriv h z + ζ * deriv g z := by
    rw [analyticSlice_def]
    have hh_at := (hhD.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hg_at := (hgD.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    exact (hh_at.add (hg_at.const_mul ζ)).deriv
  refine ⟨?_, ?_⟩
  · obtain ⟨ζ, hζ, hnorm⟩ := exists_unit_norm_add_mul_eq (h z - z) (g z)
    have hb := (norm_sub_self_and_deriv_sub_one_le_of_inOmegaAnalytic (hslice ζ hζ) hz).1
    have hrew : analyticSlice h g ζ z - z = (h z - z) + ζ * g z := by
      simp only [analyticSlice_apply]; ring
    rwa [hrew, hnorm] at hb
  · obtain ⟨ζ, hζ, hnorm⟩ := exists_unit_norm_add_mul_eq (deriv h z - 1) (deriv g z)
    have hb := (norm_sub_self_and_deriv_sub_one_le_of_inOmegaAnalytic (hslice ζ hζ) hz).2
    have hrew : deriv (analyticSlice h g ζ) z - 1 = (deriv h z - 1) + ζ * deriv g z := by
      rw [hd_slice ζ]; ring
    rwa [hrew, hnorm] at hb

/-- **Theorem 2.4 (`\label{th5}`, intermediate component growth bounds (2.7), `main.tex:256`):**
For any $f = h + \overline{g} \in \Omega_{\mathcal{H}}^0(\lambda)$ and $z \in \mathbb{D}$,
$|z| - \lambda |z|^2 \le |h(z)| - |g(z)|$ and $|h(z)| + |g(z)| \le |z| + \lambda |z|^2$. -/
theorem norm_harmonicParts_bounds_of_inOmegaHarmonicZero {lam : ℝ} {f : ℂ → ℂ}
    (hf : InOmegaHarmonicZero lam f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖z‖ - lam * ‖z‖ ^ 2 ≤ ‖harmonicAnalyticPart f z‖ - ‖harmonicCoanalyticPart f z‖ ∧
      ‖harmonicAnalyticPart f z‖ + ‖harmonicCoanalyticPart f z‖ ≤ ‖z‖ + lam * ‖z‖ ^ 2 := by
  have h := (norm_harmonicParts_sub_le_of_inOmegaHarmonicZero hf hz).1
  have h1 : ‖z‖ - ‖harmonicAnalyticPart f z‖ ≤ ‖harmonicAnalyticPart f z - z‖ := by
    rw [norm_sub_rev]
    exact norm_sub_norm_le z (harmonicAnalyticPart f z)
  have h2 : ‖harmonicAnalyticPart f z‖ - ‖z‖ ≤ ‖harmonicAnalyticPart f z - z‖ :=
    norm_sub_norm_le (harmonicAnalyticPart f z) z
  exact ⟨by linarith, by linarith⟩

/-- **Theorem 2.4 (`\label{th5}`, intermediate derivative bounds (2.8), `main.tex:257`):**
For any $f = h + \overline{g} \in \Omega_{\mathcal{H}}^0(\lambda)$ and $z \in \mathbb{D}$,
$1 - 2\lambda |z| \le |h'(z)| - |g'(z)|$ and $|h'(z)| + |g'(z)| \le 1 + 2\lambda |z|$. -/
theorem norm_deriv_harmonicParts_bounds_of_inOmegaHarmonicZero {lam : ℝ} {f : ℂ → ℂ}
    (hf : InOmegaHarmonicZero lam f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 - 2 * lam * ‖z‖ ≤
        ‖deriv (harmonicAnalyticPart f) z‖ - ‖deriv (harmonicCoanalyticPart f) z‖ ∧
      ‖deriv (harmonicAnalyticPart f) z‖ + ‖deriv (harmonicCoanalyticPart f) z‖ ≤
        1 + 2 * lam * ‖z‖ := by
  have h := (norm_harmonicParts_sub_le_of_inOmegaHarmonicZero hf hz).2
  have h1 : 1 - ‖deriv (harmonicAnalyticPart f) z‖ ≤ ‖deriv (harmonicAnalyticPart f) z - 1‖ := by
    have := norm_sub_norm_le (1 : ℂ) (deriv (harmonicAnalyticPart f) z)
    rwa [norm_one, norm_sub_rev] at this
  have h2 : ‖deriv (harmonicAnalyticPart f) z‖ - 1 ≤ ‖deriv (harmonicAnalyticPart f) z - 1‖ := by
    have := norm_sub_norm_le (deriv (harmonicAnalyticPart f) z) (1 : ℂ)
    rwa [norm_one] at this
  exact ⟨by linarith, by linarith⟩

/-- For $f \in \Omega_{\mathcal{H}}^0(\lambda)$ and $z \in \mathbb{D}$,
$\Lambda_f(z) = |f_z(z)| + |f_{\bar z}(z)| \le 1 + 2\lambda |z|$. -/
theorem maxDirectionalStretch_le_of_inOmegaHarmonicZero {lam : ℝ} {f : ℂ → ℂ}
    (hf : InOmegaHarmonicZero lam f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    maxDirectionalStretch f z ≤ 1 + 2 * lam * ‖z‖ := by
  have hharm := (inOmegaHarmonicZero_iff.mp hf).2.1.isNormalizedHarmonic.harmonicOnNhd
  rw [maxDirectionalStretch_apply, ← deriv_harmonicAnalyticPart hharm hz,
    ← norm_conj (planarWirtingerDerivBar f z), ← deriv_harmonicCoanalyticPart hharm hz]
  exact (norm_deriv_harmonicParts_bounds_of_inOmegaHarmonicZero hf hz).2

/-- **Theorem 2.4 (`\label{th5}`, growth estimate (2.5), `main.tex:240-243`):**
For any $f \in \Omega_{\mathcal{H}}^0(\lambda)$ and $z \in \mathbb{D}$,
$|z| - \lambda |z|^2 \le |f(z)| \le |z| + \lambda |z|^2$. -/
theorem norm_bounds_of_inOmegaHarmonicZero {lam : ℝ} {f : ℂ → ℂ}
    (hf : InOmegaHarmonicZero lam f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖z‖ - lam * ‖z‖ ^ 2 ≤ ‖f z‖ ∧ ‖f z‖ ≤ ‖z‖ + lam * ‖z‖ ^ 2 := by
  have hharm := (inOmegaHarmonicZero_iff.mp hf).2.1.isNormalizedHarmonic.harmonicOnNhd
  have hdecomp := harmonicAnalyticPart_add_conj_harmonicCoanalyticPart hharm hz
  have hb := norm_harmonicParts_bounds_of_inOmegaHarmonicZero hf hz
  have hlow : ‖harmonicAnalyticPart f z‖ - ‖harmonicCoanalyticPart f z‖ ≤ ‖f z‖ := by
    rw [← hdecomp, ← norm_conj (harmonicCoanalyticPart f z)]
    have := norm_sub_norm_le (harmonicAnalyticPart f z) (-conj (harmonicCoanalyticPart f z))
    simpa [sub_eq_add_neg] using this
  have hhigh : ‖f z‖ ≤ ‖harmonicAnalyticPart f z‖ + ‖harmonicCoanalyticPart f z‖ := by
    rw [← hdecomp, ← norm_conj (harmonicCoanalyticPart f z)]
    exact norm_add_le _ _
  exact ⟨hb.1.trans hlow, hhigh.trans hb.2⟩

/-- **Theorem 2.4 (`\label{th5}`, derivative estimate (2.6), `main.tex:244, 262`):**
For any $f = h + \overline{g} \in \Omega_{\mathcal{H}}^0(\lambda)$ and $z \in \mathbb{D}$,
$1 - 2\lambda |z| \le |h'(z) + \overline{g'(z)}| \le 1 + 2\lambda |z|$. -/
theorem norm_deriv_add_conj_bounds_of_inOmegaHarmonicZero {lam : ℝ} {f : ℂ → ℂ}
    (hf : InOmegaHarmonicZero lam f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 - 2 * lam * ‖z‖ ≤
        ‖deriv (harmonicAnalyticPart f) z + conj (deriv (harmonicCoanalyticPart f) z)‖ ∧
      ‖deriv (harmonicAnalyticPart f) z + conj (deriv (harmonicCoanalyticPart f) z)‖ ≤
        1 + 2 * lam * ‖z‖ := by
  have hb := norm_deriv_harmonicParts_bounds_of_inOmegaHarmonicZero hf hz
  have hlow : ‖deriv (harmonicAnalyticPart f) z‖ - ‖deriv (harmonicCoanalyticPart f) z‖ ≤
      ‖deriv (harmonicAnalyticPart f) z + conj (deriv (harmonicCoanalyticPart f) z)‖ := by
    rw [← norm_conj (deriv (harmonicCoanalyticPart f) z)]
    have := norm_sub_norm_le (deriv (harmonicAnalyticPart f) z)
      (-conj (deriv (harmonicCoanalyticPart f) z))
    simpa [sub_eq_add_neg] using this
  have hhigh :
      ‖deriv (harmonicAnalyticPart f) z + conj (deriv (harmonicCoanalyticPart f) z)‖ ≤
        ‖deriv (harmonicAnalyticPart f) z‖ + ‖deriv (harmonicCoanalyticPart f) z‖ := by
    rw [← norm_conj (deriv (harmonicCoanalyticPart f) z)]
    exact norm_add_le _ _
  exact ⟨hb.1.trans hlow, hhigh.trans hb.2⟩

/-- Quadratic extremal function $f_3(z) = z + \lambda \eta z^2$ from Theorems 2.4 and 2.6
(`main.tex:246, 286`). -/
def harmonicQuadraticWitness (lam : ℝ) (η : ℂ) (z : ℂ) : ℂ :=
  z + (lam : ℂ) * η * z ^ 2

theorem harmonicQuadraticWitness_def (lam : ℝ) (η : ℂ) :
    harmonicQuadraticWitness lam η = fun z ↦ z + (lam : ℂ) * η * z ^ 2 := by rfl

@[simp, grind =]
theorem harmonicQuadraticWitness_apply (lam : ℝ) (η z : ℂ) :
    harmonicQuadraticWitness lam η z = z + (lam : ℂ) * η * z ^ 2 := by rfl

theorem deriv_harmonicQuadraticWitness (lam : ℝ) (η z : ℂ) :
    deriv (harmonicQuadraticWitness lam η) z = 1 + 2 * (lam : ℂ) * η * z := by
  have hd : HasDerivAt (harmonicQuadraticWitness lam η) (1 + 2 * (lam : ℂ) * η * z) z := by
    unfold harmonicQuadraticWitness
    refine ((hasDerivAt_id z).add
      ((hasDerivAt_pow 2 z).const_mul ((lam : ℂ) * η))).congr_deriv ?_
    push_cast
    ring
  exact hd.deriv

/-- For $\lambda > 0$ and $|\eta| = 1$, $f_3(z) = z + \lambda \eta z^2$ belongs to
$\Omega_{\mathcal{H}}^0(\lambda)$ (`main.tex:246`). -/
theorem inOmegaHarmonicZero_harmonicQuadraticWitness {lam : ℝ} (hlam : 0 < lam) {η : ℂ}
    (hη : ‖η‖ = 1) :
    InOmegaHarmonicZero lam (harmonicQuadraticWitness lam η) := by
  have hfn : harmonicQuadraticWitness lam η =
      fun z ↦ harmonicQuadraticWitness lam η z + conj ((fun _ : ℂ ↦ (0 : ℂ)) z) := by
    ext z; simp
  have hhD : DifferentiableOn ℂ (harmonicQuadraticWitness lam η) (ball 0 1) :=
    differentiableOn_id.add ((differentiableOn_pow 2).const_mul ((lam : ℂ) * η))
  rw [hfn, inOmegaHarmonicZero_add_conj_iff hhD (differentiableOn_const (0 : ℂ)) rfl]
  refine ⟨hlam, isNormalizedAnalytic_iff.mpr ⟨hhD, by simp [harmonicQuadraticWitness_apply],
    by simp [deriv_harmonicQuadraticWitness]⟩, by simp, fun z hz ↦ ?_⟩
  rw [harmonicQuadraticWitness_apply, deriv_harmonicQuadraticWitness, deriv_const z (0 : ℂ),
    mul_zero, sub_zero, norm_zero, sub_zero]
  have hsub : z + (lam : ℂ) * η * z ^ 2 - z * (1 + 2 * (lam : ℂ) * η * z) =
      -((lam : ℂ) * η * z ^ 2) := by ring
  rw [hsub, norm_neg, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hlam.le, hη, mul_one,
    norm_pow]
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hpow : ‖z‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg z) hz1 (by decide)
  nlinarith

/-- **Theorem 2.4 (`\label{th5}`, upper-bound sharpness of $f_3$, `main.tex:246, 264`):**
For $\lambda > 0$ and $z \ne 0$, choosing $\eta = \bar z / |z|$ gives $|\eta| = 1$,
$|f_3(z)| = |z| + \lambda |z|^2$, and $|f_3'(z)| = 1 + 2\lambda |z|$. -/
theorem norm_harmonicQuadraticWitness_eq_upper {lam : ℝ} (hlam : 0 < lam) {z : ℂ} (hz : z ≠ 0) :
    ‖conj z / (‖z‖ : ℂ)‖ = 1 ∧
      ‖harmonicQuadraticWitness lam (conj z / (‖z‖ : ℂ)) z‖ = ‖z‖ + lam * ‖z‖ ^ 2 ∧
      ‖deriv (harmonicQuadraticWitness lam (conj z / (‖z‖ : ℂ))) z‖ = 1 + 2 * lam * ‖z‖ := by
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hη : ‖conj z / (‖z‖ : ℂ)‖ = 1 := by
    rw [norm_div, norm_conj, norm_real, Real.norm_of_nonneg hnorm_pos.le, div_self hnorm_pos.ne']
  have hηz : (conj z / (‖z‖ : ℂ)) * z = (‖z‖ : ℂ) := by
    rw [div_mul_eq_mul_div, mul_comm (conj z), mul_conj, normSq_eq_norm_sq, ofReal_pow, sq,
      mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr hnorm_pos.ne')]
  refine ⟨hη, ?_, ?_⟩
  · rw [harmonicQuadraticWitness_apply]
    have hrew : z + (lam : ℂ) * (conj z / (‖z‖ : ℂ)) * z ^ 2 =
        ((1 + lam * ‖z‖ : ℝ) : ℂ) * z := by
      calc
        z + (lam : ℂ) * (conj z / (‖z‖ : ℂ)) * z ^ 2
            = z + (lam : ℂ) * ((conj z / (‖z‖ : ℂ)) * z) * z := by ring
        _ = z + (lam : ℂ) * (‖z‖ : ℂ) * z := by rw [hηz]
        _ = ((1 + lam * ‖z‖ : ℝ) : ℂ) * z := by push_cast; ring
    rw [hrew, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
    ring
  · rw [deriv_harmonicQuadraticWitness]
    have hrew : 1 + 2 * (lam : ℂ) * (conj z / (‖z‖ : ℂ)) * z =
        ((1 + 2 * lam * ‖z‖ : ℝ) : ℂ) := by
      calc
        1 + 2 * (lam : ℂ) * (conj z / (‖z‖ : ℂ)) * z
            = 1 + 2 * (lam : ℂ) * ((conj z / (‖z‖ : ℂ)) * z) := by ring
        _ = 1 + 2 * (lam : ℂ) * (‖z‖ : ℂ) := by rw [hηz]
        _ = ((1 + 2 * lam * ‖z‖ : ℝ) : ℂ) := by push_cast; ring
    rw [hrew, norm_real, Real.norm_of_nonneg (by positivity)]

/-- **Theorem 2.4 (`\label{th5}`, lower-bound sharpness of $f_3$, `main.tex:246, 264`):**
For $\lambda > 0$ and $z \ne 0$ with $2\lambda |z| \le 1$, choosing $\eta = -\bar z / |z|$ gives
$|\eta| = 1$, $|f_3(z)| = |z| - \lambda |z|^2$, and $|f_3'(z)| = 1 - 2\lambda |z|$. -/
theorem norm_harmonicQuadraticWitness_eq_lower {lam : ℝ} (_hlam : 0 < lam) {z : ℂ} (hz : z ≠ 0)
    (hle : 2 * lam * ‖z‖ ≤ 1) :
    ‖-conj z / (‖z‖ : ℂ)‖ = 1 ∧
      ‖harmonicQuadraticWitness lam (-conj z / (‖z‖ : ℂ)) z‖ = ‖z‖ - lam * ‖z‖ ^ 2 ∧
      ‖deriv (harmonicQuadraticWitness lam (-conj z / (‖z‖ : ℂ))) z‖ = 1 - 2 * lam * ‖z‖ := by
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hη : ‖-conj z / (‖z‖ : ℂ)‖ = 1 := by
    rw [norm_div, norm_neg, norm_conj, norm_real, Real.norm_of_nonneg hnorm_pos.le,
      div_self hnorm_pos.ne']
  have hηz : (-conj z / (‖z‖ : ℂ)) * z = -(‖z‖ : ℂ) := by
    rw [neg_div, neg_mul, div_mul_eq_mul_div, mul_comm (conj z), mul_conj, normSq_eq_norm_sq,
      ofReal_pow, sq, mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr hnorm_pos.ne')]
  refine ⟨hη, ?_, ?_⟩
  · rw [harmonicQuadraticWitness_apply]
    have hrew : z + (lam : ℂ) * (-conj z / (‖z‖ : ℂ)) * z ^ 2 =
        ((1 - lam * ‖z‖ : ℝ) : ℂ) * z := by
      calc
        z + (lam : ℂ) * (-conj z / (‖z‖ : ℂ)) * z ^ 2
            = z + (lam : ℂ) * ((-conj z / (‖z‖ : ℂ)) * z) * z := by ring
        _ = z + (lam : ℂ) * (-(‖z‖ : ℂ)) * z := by rw [hηz]
        _ = ((1 - lam * ‖z‖ : ℝ) : ℂ) * z := by push_cast; ring
    rw [hrew, norm_mul, norm_real, Real.norm_of_nonneg (by nlinarith)]
    ring
  · rw [deriv_harmonicQuadraticWitness]
    have hrew : 1 + 2 * (lam : ℂ) * (-conj z / (‖z‖ : ℂ)) * z =
        ((1 - 2 * lam * ‖z‖ : ℝ) : ℂ) := by
      calc
        1 + 2 * (lam : ℂ) * (-conj z / (‖z‖ : ℂ)) * z
            = 1 + 2 * (lam : ℂ) * ((-conj z / (‖z‖ : ℂ)) * z) := by ring
        _ = 1 + 2 * (lam : ℂ) * (-(‖z‖ : ℂ)) := by rw [hηz]
        _ = ((1 - 2 * lam * ‖z‖ : ℝ) : ℂ) := by push_cast; ring
    rw [hrew, norm_real, Real.norm_of_nonneg (by linarith)]

/-- **Theorem 2.5 (`\label{th6}`, convexity of $\Omega_{\mathcal{H}}^0(\lambda)$,
`main.tex:268-280`):**
The class $\Omega_{\mathcal{H}}^0(\lambda)$ is a convex subset of $\mathbb{C} \to \mathbb{C}$. -/
theorem convex_omegaHarmonicZero (lam : ℝ) : Convex ℝ (OmegaHarmonicZero lam) := by
  intro f₁ hf₁ f₂ hf₂ a b ha hb hab
  rw [mem_omegaHarmonicZero_iff, inOmegaHarmonicZero_iff] at hf₁ hf₂ ⊢
  set h₁ := harmonicAnalyticPart f₁
  set g₁ := harmonicCoanalyticPart f₁
  set h₂ := harmonicAnalyticPart f₂
  set g₂ := harmonicCoanalyticPart f₂
  set h : ℂ → ℂ := fun z ↦ (a : ℂ) * h₁ z + (b : ℂ) * h₂ z
  set g : ℂ → ℂ := fun z ↦ (a : ℂ) * g₁ z + (b : ℂ) * g₂ z
  have hharm₁ := hf₁.2.1.isNormalizedHarmonic.harmonicOnNhd
  have hharm₂ := hf₂.2.1.isNormalizedHarmonic.harmonicOnNhd
  have hh₁D := differentiableOn_harmonicAnalyticPart hharm₁
  have hg₁D := differentiableOn_harmonicCoanalyticPart hharm₁
  have hh₂D := differentiableOn_harmonicAnalyticPart hharm₂
  have hg₂D := differentiableOn_harmonicCoanalyticPart hharm₂
  have hhD : DifferentiableOn ℂ h (ball 0 1) :=
    (hh₁D.const_mul (a : ℂ)).add (hh₂D.const_mul (b : ℂ))
  have hgD : DifferentiableOn ℂ g (ball 0 1) :=
    (hg₁D.const_mul (a : ℂ)).add (hg₂D.const_mul (b : ℂ))
  have hg0 : g 0 = 0 := by
    simp [g, g₁, g₂, harmonicCoanalyticPart_zero]
  have hcomb_eq (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      (a • f₁ + b • f₂) z = h z + conj (g z) := by
    change a • f₁ z + b • f₂ z = h z + conj (g z)
    rw [← harmonicAnalyticPart_add_conj_harmonicCoanalyticPart hharm₁ hz,
      ← harmonicAnalyticPart_add_conj_harmonicCoanalyticPart hharm₂ hz,
      Complex.real_smul, Complex.real_smul]
    simp only [h, g, h₁, g₁, h₂, g₂, map_add, map_mul, conj_ofReal]
    ring
  have hharm : HarmonicOnNhd (a • f₁ + b • f₂) (ball (0 : ℂ) 1) := by
    have hharm_hg := harmonicOnNhd_add_conj_of_analyticOnNhd
      (hhD.analyticOnNhd isOpen_ball) (hgD.analyticOnNhd isOpen_ball)
    intro z hz
    exact (harmonicAt_congr_nhds
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hcomb_eq)).mpr (hharm_hg z hz)
  have heq_h : EqOn (harmonicAnalyticPart (a • f₁ + b • f₂)) h (ball 0 1) :=
    fun z hz ↦ harmonicAnalyticPart_eq_of_add_conj hhD hgD hg0 hcomb_eq hz
  have heq_g : EqOn (harmonicCoanalyticPart (a • f₁ + b • f₂)) g (ball 0 1) :=
    fun z hz ↦ harmonicCoanalyticPart_eq_of_add_conj hhD hgD hg0 hcomb_eq hz
  have hdh {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
      deriv (harmonicAnalyticPart (a • f₁ + b • f₂)) z =
        (a : ℂ) * deriv h₁ z + (b : ℂ) * deriv h₂ z := by
    rw [(heq_h.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq]
    have hh₁_at := (hh₁D.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hh₂_at := (hh₂D.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    exact ((hh₁_at.const_mul (a : ℂ)).add (hh₂_at.const_mul (b : ℂ))).deriv
  have hdg {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
      deriv (harmonicCoanalyticPart (a • f₁ + b • f₂)) z =
        (a : ℂ) * deriv g₁ z + (b : ℂ) * deriv g₂ z := by
    rw [(heq_g.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq]
    have hg₁_at := (hg₁D.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hg₂_at := (hg₂D.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    exact ((hg₁_at.const_mul (a : ℂ)).add (hg₂_at.const_mul (b : ℂ))).deriv
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hab_c : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
  rw [isNormalizedHarmonicZero_iff, isNormalizedHarmonic_iff]
  refine ⟨hf₁.1, ⟨⟨hharm, ?_, ?_⟩, ?_⟩, fun z hz ↦ ?_⟩
  · change a • f₁ 0 + b • f₂ 0 = 0
    simp [hf₁.2.1.isNormalizedHarmonic.map_zero, hf₂.2.1.isNormalizedHarmonic.map_zero]
  · rw [← deriv_harmonicAnalyticPart hharm h0, hdh h0,
      hf₁.2.1.isNormalizedHarmonic.isNormalizedAnalytic_harmonicAnalyticPart.deriv_zero,
      hf₂.2.1.isNormalizedHarmonic.isNormalizedAnalytic_harmonicAnalyticPart.deriv_zero,
      mul_one, mul_one, hab_c]
  · have hbar := hdg h0
    rw [deriv_harmonicCoanalyticPart hharm h0, hf₁.2.1.deriv_harmonicCoanalyticPart_zero,
      hf₂.2.1.deriv_harmonicCoanalyticPart_zero, mul_zero, mul_zero, add_zero, map_eq_zero] at hbar
    exact hbar
  · rw [heq_h hz, heq_g hz, hdh hz, hdg hz]
    have hrew_h : h z - z * ((a : ℂ) * deriv h₁ z + (b : ℂ) * deriv h₂ z) =
        (a : ℂ) * (h₁ z - z * deriv h₁ z) + (b : ℂ) * (h₂ z - z * deriv h₂ z) := by
      dsimp only [h]; ring
    have hrew_g : g z - z * ((a : ℂ) * deriv g₁ z + (b : ℂ) * deriv g₂ z) =
        (a : ℂ) * (g₁ z - z * deriv g₁ z) + (b : ℂ) * (g₂ z - z * deriv g₂ z) := by
      dsimp only [g]; ring
    rw [hrew_h, hrew_g]
    have htri_h := norm_add_le ((a : ℂ) * (h₁ z - z * deriv h₁ z))
      ((b : ℂ) * (h₂ z - z * deriv h₂ z))
    have htri_g := norm_add_le ((a : ℂ) * (g₁ z - z * deriv g₁ z))
      ((b : ℂ) * (g₂ z - z * deriv g₂ z))
    simp only [norm_mul, norm_real, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      at htri_h htri_g
    have hi₁ := hf₁.2.2 z hz
    have hi₂ := hf₂.2.2 z hz
    have hnn₁ : 0 ≤ ‖h₁ z - z * deriv h₁ z‖ + ‖g₁ z - z * deriv g₁ z‖ := by positivity
    have hnn₂ : 0 ≤ ‖h₂ z - z * deriv h₂ z‖ + ‖g₂ z - z * deriv g₂ z‖ := by positivity
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      linarith
    · nlinarith

/-- **Theorem 2.5 (`\label{th6}`, finite convex combination closure, `main.tex:268-280`):**
If $f_k \in \Omega_{\mathcal{H}}^0(\lambda)$ for all $k \in s$, $t_k \ge 0$ for all $k \in s$,
and $\sum_{k \in s} t_k = 1$, then $\sum_{k \in s} t_k f_k \in \Omega_{\mathcal{H}}^0(\lambda)$. -/
theorem inOmegaHarmonicZero_finset_sum_mul {ι : Type*} {s : Finset ι} {lam : ℝ}
    {t : ι → ℝ} {f : ι → ℂ → ℂ} (ht_nonneg : ∀ k ∈ s, 0 ≤ t k)
    (ht_sum : ∑ k ∈ s, t k = 1) (hf : ∀ k ∈ s, InOmegaHarmonicZero lam (f k)) :
    InOmegaHarmonicZero lam (fun z ↦ ∑ k ∈ s, (t k : ℂ) * f k z) := by
  have hmem := (convex_omegaHarmonicZero lam).sum_mem ht_nonneg ht_sum fun k hk ↦
    (mem_omegaHarmonicZero_iff.mpr (hf k hk))
  rw [mem_omegaHarmonicZero_iff] at hmem
  convert hmem using 1
  ext z
  simp [Finset.sum_apply, Complex.real_smul]

/-- **Theorem 2.6 (`\label{th7}`, Jacobian upper bound, `main.tex:283-295`):**
For any $f \in \Omega_{\mathcal{H}}^0(\lambda)$ and $z \in \mathbb{D}$,
$J_f(z) \le (1 + 2\lambda |z|)^2$. -/
theorem complexJacobian_le_of_inOmegaHarmonicZero {lam : ℝ} {f : ℂ → ℂ}
    (hf : InOmegaHarmonicZero lam f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    complexJacobian f z ≤ (1 + 2 * lam * ‖z‖) ^ 2 := by
  have hharm := (inOmegaHarmonicZero_iff.mp hf).2.1.isNormalizedHarmonic.harmonicOnNhd
  rw [complexJacobian_eq_norm_deriv_harmonicParts hharm hz]
  have hd := (norm_deriv_harmonicParts_bounds_of_inOmegaHarmonicZero hf hz).2
  have hdh_le : ‖deriv (harmonicAnalyticPart f) z‖ ≤ 1 + 2 * lam * ‖z‖ := by
    linarith [norm_nonneg (deriv (harmonicCoanalyticPart f) z)]
  have hlam_pos := (inOmegaHarmonicZero_iff.mp hf).1
  have hsq : ‖deriv (harmonicAnalyticPart f) z‖ ^ 2 ≤ (1 + 2 * lam * ‖z‖) ^ 2 :=
    sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
      exact hdh_le)
  linarith [sq_nonneg ‖deriv (harmonicCoanalyticPart f) z‖]

/-- **Theorem 2.6 (`\label{th7}`, Jacobian sharpness, `main.tex:286, 296-298`):**
For $\lambda > 0$ and $z \ne 0$, the quadratic witness $f_3(w) = w + \lambda \eta w^2$ with
$\eta = \bar z / |z|$ achieves $J_{f_3}(z) = (1 + 2\lambda |z|)^2$. -/
theorem complexJacobian_harmonicQuadraticWitness_eq {lam : ℝ} (hlam : 0 < lam) {z : ℂ}
    (hz : z ≠ 0) :
    complexJacobian (harmonicQuadraticWitness lam (conj z / (‖z‖ : ℂ))) z =
      (1 + 2 * lam * ‖z‖) ^ 2 := by
  set η : ℂ := conj z / (‖z‖ : ℂ)
  have hfn : harmonicQuadraticWitness lam η =
      fun w ↦ harmonicQuadraticWitness lam η w + conj ((fun _ : ℂ ↦ (0 : ℂ)) w) := by
    ext w; simp
  have hhAt : DifferentiableAt ℂ (harmonicQuadraticWitness lam η) z :=
    differentiableAt_id.add ((differentiableAt_pow 2).const_mul ((lam : ℂ) * η))
  rw [hfn, complexJacobian_add_conj hhAt (differentiableAt_const (0 : ℂ)),
    deriv_const z (0 : ℂ), norm_zero, (norm_harmonicQuadraticWitness_eq_upper hlam hz).2.2]
  ring

/-- **Theorem 2.7 (`\label{th8}`, chordal Lipschitz estimate (2.9)–(2.10), `main.tex:307-317`):**
For any $f = h + \overline{g} \in \Omega_{\mathcal{H}}^0(\lambda)$ and $z_1, z_2 \in \mathbb{D}$,
$|f(z_1) - f(z_2)| \le |h(z_1) - h(z_2)| + |g(z_1) - g(z_2)| \le (1 + 2\lambda)|z_1 - z_2|$. -/
theorem norm_sub_le_of_inOmegaHarmonicZero {lam : ℝ} {f : ℂ → ℂ}
    (hf : InOmegaHarmonicZero lam f) {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ ball (0 : ℂ) 1)
    (hz₂ : z₂ ∈ ball (0 : ℂ) 1) :
    ‖f z₁ - f z₂‖ ≤ (1 + 2 * lam) * ‖z₁ - z₂‖ := by
  set h := harmonicAnalyticPart f
  set g := harmonicCoanalyticPart f
  have hharm := (inOmegaHarmonicZero_iff.mp hf).2.1.isNormalizedHarmonic.harmonicOnNhd
  have hhD := differentiableOn_harmonicAnalyticPart hharm
  have hgD := differentiableOn_harmonicCoanalyticPart hharm
  obtain ⟨ζ, hζ, hnorm⟩ := exists_unit_norm_add_mul_eq (h z₁ - h z₂) (g z₁ - g z₂)
  have hslice : InOmegaAnalytic lam (analyticSlice h g ζ) :=
    ((inOmegaHarmonicZero_iff_forall_analyticSlice_inOmegaAnalytic hharm
      (inOmegaHarmonicZero_iff.mp hf).2.1.isNormalizedHarmonic.map_zero).mp hf)
      ζ hζ
  have hd_le : ∀ w ∈ ball (0 : ℂ) 1, ‖deriv (analyticSlice h g ζ) w‖ ≤ 1 + 2 * lam := by
    intro w hw
    have hb := (norm_sub_self_and_deriv_sub_one_le_of_inOmegaAnalytic hslice hw).2
    have htri : ‖deriv (analyticSlice h g ζ) w‖ - 1 ≤ ‖deriv (analyticSlice h g ζ) w - 1‖ := by
      have := norm_sub_norm_le (deriv (analyticSlice h g ζ) w) (1 : ℂ)
      rwa [norm_one] at this
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hlam_pos := (inOmegaHarmonicZero_iff.mp hf).1
    nlinarith
  have hsliceD := (inOmegaAnalytic_iff.mp hslice).2.1.differentiableOn
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun w hw ↦ hsliceD.differentiableAt (isOpen_ball.mem_nhds hw)) hd_le
    (convex_ball 0 1) hz₂ hz₁
  have hrew : analyticSlice h g ζ z₁ - analyticSlice h g ζ z₂ =
      (h z₁ - h z₂) + ζ * (g z₁ - g z₂) := by
    simp only [analyticSlice_apply]; ring
  rw [hrew, hnorm] at hmvt
  have hf_sub : f z₁ - f z₂ = (h z₁ - h z₂) + conj (g z₁ - g z₂) := by
    rw [← harmonicAnalyticPart_add_conj_harmonicCoanalyticPart hharm hz₁,
      ← harmonicAnalyticPart_add_conj_harmonicCoanalyticPart hharm hz₂, map_sub]
    dsimp only [h, g]
    ring
  calc
    ‖f z₁ - f z₂‖ = ‖(h z₁ - h z₂) + conj (g z₁ - g z₂)‖ := by rw [hf_sub]
    _ ≤ ‖h z₁ - h z₂‖ + ‖conj (g z₁ - g z₂)‖ := norm_add_le _ _
    _ = ‖h z₁ - h z₂‖ + ‖g z₁ - g z₂‖ := by rw [norm_conj]
    _ ≤ (1 + 2 * lam) * ‖z₁ - z₂‖ := hmvt

/-- Every $f \in \Omega_{\mathcal{H}}^0(\lambda)$ is $(1 + 2\lambda)$-Lipschitz on
`Metric.ball (0 : ℂ) 1` (`main.tex:316-318`). -/
theorem lipschitzOnWith_ball_of_inOmegaHarmonicZero {lam : ℝ} {f : ℂ → ℂ}
    (hf : InOmegaHarmonicZero lam f) :
    LipschitzOnWith (Real.toNNReal (1 + 2 * lam)) f (ball (0 : ℂ) 1) := by
  have hlam_pos := (inOmegaHarmonicZero_iff.mp hf).1
  refine LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_
  rw [Real.coe_toNNReal _ (by linarith), dist_eq_norm, dist_eq_norm]
  exact norm_sub_le_of_inOmegaHarmonicZero hf hz₁ hz₂

/-- Every $f \in \Omega_{\mathcal{H}}^0(\lambda)$ is uniformly continuous on
`Metric.ball (0 : ℂ) 1` (`main.tex:318`). -/
theorem uniformContinuousOn_ball_of_inOmegaHarmonicZero {lam : ℝ} {f : ℂ → ℂ}
    (hf : InOmegaHarmonicZero lam f) :
    UniformContinuousOn f (ball (0 : ℂ) 1) :=
  (lipschitzOnWith_ball_of_inOmegaHarmonicZero hf).uniformContinuousOn

/-- If $f \in \Omega_{\mathcal{H}}^0(\lambda)$ is continuous on `Metric.closedBall (0 : ℂ) 1`,
then $f$ is $(1 + 2\lambda)$-Lipschitz on `Metric.closedBall (0 : ℂ) 1` (`main.tex:318-323`). -/
theorem lipschitzOnWith_closedBall_of_inOmegaHarmonicZero {lam : ℝ} {f : ℂ → ℂ}
    (hf : InOmegaHarmonicZero lam f) (hcont : ContinuousOn f (closedBall (0 : ℂ) 1)) :
    LipschitzOnWith (Real.toNNReal (1 + 2 * lam)) f (closedBall (0 : ℂ) 1) := by
  have hlam_pos := (inOmegaHarmonicZero_iff.mp hf).1
  refine LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_
  rw [Real.coe_toNNReal _ (by linarith), dist_eq_norm, dist_eq_norm]
  have hle_r : ∀ r ∈ Ioo (0 : ℝ) 1,
      ‖f ((r : ℂ) * z₁) - f ((r : ℂ) * z₂)‖ ≤ (1 + 2 * lam) * ‖z₁ - z₂‖ := fun r hr ↦ by
    have hrz₁ : (r : ℂ) * z₁ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr.1.le]
      have hz₁_le : ‖z₁‖ ≤ 1 := mem_closedBall_zero_iff.mp hz₁
      nlinarith [norm_nonneg z₁, hr.1, hr.2]
    have hrz₂ : (r : ℂ) * z₂ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr.1.le]
      have hz₂_le : ‖z₂‖ ≤ 1 := mem_closedBall_zero_iff.mp hz₂
      nlinarith [norm_nonneg z₂, hr.1, hr.2]
    calc
      ‖f ((r : ℂ) * z₁) - f ((r : ℂ) * z₂)‖
          ≤ (1 + 2 * lam) * ‖(r : ℂ) * z₁ - (r : ℂ) * z₂‖ :=
        norm_sub_le_of_inOmegaHarmonicZero hf hrz₁ hrz₂
      _ = (1 + 2 * lam) * (r * ‖z₁ - z₂‖) := by
        rw [← mul_sub, norm_mul, norm_real, Real.norm_of_nonneg hr.1.le]
      _ ≤ (1 + 2 * lam) * (1 * ‖z₁ - z₂‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hr.2.le (norm_nonneg _)) (by linarith)
      _ = (1 + 2 * lam) * ‖z₁ - z₂‖ := by ring
  have hmaps (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) :
      MapsTo (fun r : ℝ ↦ (r : ℂ) * z) (Icc (0 : ℝ) 1) (closedBall (0 : ℂ) 1) := fun r hr ↦ by
    rw [mem_closedBall_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr.1]
    have hz_le : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    nlinarith [norm_nonneg z, hr.1, hr.2]
  have htend (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) :
      Tendsto (fun r : ℝ ↦ f ((r : ℂ) * z)) (𝓝[<] 1) (𝓝 (f z)) := by
    have hcont_rz : Continuous (fun r : ℝ ↦ (r : ℂ) * z) :=
      Complex.continuous_ofReal.mul continuous_const
    have hcomp : ContinuousOn (fun r : ℝ ↦ f ((r : ℂ) * z)) (Icc (0 : ℝ) 1) :=
      hcont.comp hcont_rz.continuousOn (hmaps z hz)
    have hca := (hcomp 1 ⟨zero_le_one, le_rfl⟩).tendsto
    simp only [ofReal_one, one_mul] at hca
    exact hca.mono_left (nhdsWithin_le_iff.mpr (Icc_mem_nhdsLT one_pos))
  exact le_of_tendsto ((htend z₁ hz₁).sub (htend z₂ hz₂)).norm
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT one_pos) hle_r)

private lemma lipschitzWith_exp_ofReal_mul_I :
    LipschitzWith 1 (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * I)) := by
  have hd (θ : ℝ) : HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * I))
      (Complex.exp ((θ : ℂ) * I) * (1 * I)) θ :=
    (Complex.hasDerivAt_exp ((θ : ℂ) * I)).comp θ
      ((hasDerivAt_id θ).ofReal_comp.mul_const I)
  refine lipschitzWith_of_nnNorm_deriv_le (fun θ ↦ (hd θ).differentiableAt) (fun θ ↦ ?_)
  rw [← NNReal.coe_le_coe, coe_nnNorm, (hd θ).deriv, one_mul, norm_mul,
    norm_exp_ofReal_mul_I, norm_I, mul_one, NNReal.coe_one]

/-- **Theorem 2.7 (`\label{th8}`, rectifiability / bounded variation of the boundary curve,
`main.tex:320-327`):**
For any $f \in \Omega_{\mathcal{H}}^0(\lambda)$ continuous on `Metric.closedBall (0 : ℂ) 1`, the
boundary parametrization $\theta \mapsto f(e^{i\theta})$ has bounded variation on $[0, 2\pi]$ with
total variation at most $2\pi(1 + 2\lambda)$. -/
theorem boundedVariationOn_boundaryCurve_of_inOmegaHarmonicZero {lam : ℝ} {f : ℂ → ℂ}
    (hf : InOmegaHarmonicZero lam f) (hcont : ContinuousOn f (closedBall (0 : ℂ) 1)) :
    BoundedVariationOn (fun θ : ℝ ↦ f (Complex.exp ((θ : ℂ) * I))) (Icc 0 (2 * Real.pi)) ∧
      eVariationOn (fun θ : ℝ ↦ f (Complex.exp ((θ : ℂ) * I))) (Icc 0 (2 * Real.pi)) ≤
        ENNReal.ofReal ((1 + 2 * lam) * (2 * Real.pi)) := by
  have hlam_pos := (inOmegaHarmonicZero_iff.mp hf).1
  have hlip_f := lipschitzOnWith_closedBall_of_inOmegaHarmonicZero hf hcont
  have hmaps : MapsTo (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * I)) (Icc 0 (2 * Real.pi))
      (closedBall (0 : ℂ) 1) := fun θ _ ↦ by
    rw [mem_closedBall_zero_iff, norm_exp_ofReal_mul_I]
  have hlip_γ : LipschitzOnWith (Real.toNNReal (1 + 2 * lam))
      (fun θ : ℝ ↦ f (Complex.exp ((θ : ℂ) * I))) (Icc 0 (2 * Real.pi)) := by
    have hcomp := hlip_f.comp lipschitzWith_exp_ofReal_mul_I.lipschitzOnWith hmaps
    rw [mul_one] at hcomp
    exact hcomp
  refine ⟨?_, ?_⟩
  · exact hlip_γ.comp_boundedVariationOn (mapsTo_id _)
      (BoundedVariationOn.id_Icc 0 (2 * Real.pi))
  · calc
      eVariationOn (fun θ : ℝ ↦ f (Complex.exp ((θ : ℂ) * I))) (Icc 0 (2 * Real.pi))
          ≤ (Real.toNNReal (1 + 2 * lam) : ℝ≥0∞) *
              eVariationOn id (Icc 0 (2 * Real.pi)) :=
        hlip_γ.comp_eVariationOn_le (mapsTo_id _)
      _ = ENNReal.ofReal (1 + 2 * lam) * ENNReal.ofReal (2 * Real.pi - 0) := by
        rw [eVariationOn_id_Icc]
        rfl
      _ = ENNReal.ofReal ((1 + 2 * lam) * (2 * Real.pi)) := by
        rw [sub_zero, ← ENNReal.ofReal_mul (by linarith)]

/-- For $F \in \Omega(\lambda)$ with $\lambda \le 1/2$,
$\mathrm{Re}(F'(z)) \ge 1 - 2\lambda |z| \ge 1 - |z| > 0$ for all $z \in \mathbb{D}$
(`main.tex:329`). -/
theorem one_sub_norm_le_re_deriv_of_inOmegaAnalytic {lam : ℝ} {F : ℂ → ℂ}
    (hF : InOmegaAnalytic lam F) (hlam : lam ≤ 1 / 2) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 - ‖z‖ ≤ (deriv F z).re ∧ 0 < (deriv F z).re := by
  have hb := (norm_sub_self_and_deriv_sub_one_le_of_inOmegaAnalytic hF hz).2
  have hre : 1 - (deriv F z).re ≤ ‖deriv F z - 1‖ := by
    have h := Complex.re_le_norm (1 - deriv F z)
    rwa [norm_sub_rev, sub_re, one_re] at h
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1 : 1 - ‖z‖ ≤ (deriv F z).re := by nlinarith [norm_nonneg z]
  exact ⟨h1, by linarith⟩

private lemma openSegment_mem_ball_of_mem_closedBall {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ closedBall (0 : ℂ) 1) (hz₂ : z₂ ∈ closedBall (0 : ℂ) 1) (hne : z₁ ≠ z₂)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ((1 - t : ℝ) : ℂ) * z₁ + (t : ℂ) * z₂ ∈ ball (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff] at hz₁ hz₂
  rw [mem_ball_zero_iff]
  have hid : ‖((1 - t : ℝ) : ℂ) * z₁ + (t : ℂ) * z₂‖ ^ 2 =
      (1 - t) * ‖z₁‖ ^ 2 + t * ‖z₂‖ ^ 2 - t * (1 - t) * ‖z₁ - z₂‖ ^ 2 := by
    simp only [← normSq_eq_norm_sq]
    have hmul : (((1 - t : ℝ) : ℂ) * z₁ + (t : ℂ) * z₂) *
          conj (((1 - t : ℝ) : ℂ) * z₁ + (t : ℂ) * z₂) =
        ((1 - t : ℝ) : ℂ) * (z₁ * conj z₁) + (t : ℂ) * (z₂ * conj z₂) -
          ((t * (1 - t) : ℝ) : ℂ) * ((z₁ - z₂) * conj (z₁ - z₂)) := by
      simp only [map_add, map_sub, map_mul, conj_ofReal]
      push_cast
      ring
    have hre := congrArg Complex.re hmul
    simpa only [mul_conj, sub_re, add_re, re_ofReal_mul, ofReal_re] using hre
  have hdiff_pos : 0 < ‖z₁ - z₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hz₁_sq : ‖z₁‖ ^ 2 ≤ 1 := sq_le_one_iff₀ (norm_nonneg z₁) |>.mpr hz₁
  have hz₂_sq : ‖z₂‖ ^ 2 ≤ 1 := sq_le_one_iff₀ (norm_nonneg z₂) |>.mpr hz₂
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht.2
  have hprod_pos : 0 < t * (1 - t) * ‖z₁ - z₂‖ ^ 2 :=
    mul_pos (mul_pos ht.1 h1t_pos) hdiff_pos
  have hlin_le : (1 - t) * ‖z₁‖ ^ 2 + t * ‖z₂‖ ^ 2 ≤ 1 := by
    calc
      (1 - t) * ‖z₁‖ ^ 2 + t * ‖z₂‖ ^ 2 ≤ (1 - t) * 1 + t * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hz₁_sq h1t_pos.le)
          (mul_le_mul_of_nonneg_left hz₂_sq ht.1.le)
      _ = 1 := by ring
  have hsq_lt : ‖((1 - t : ℝ) : ℂ) * z₁ + (t : ℂ) * z₂‖ ^ 2 < 1 := by linarith
  nlinarith [norm_nonneg (((1 - t : ℝ) : ℂ) * z₁ + (t : ℂ) * z₂)]

/-- **Theorem 2.7 (`\label{th8}`, boundary univalence of $F \in \Omega(\lambda)$ for
$\lambda \le 1/2$, `main.tex:329`):**
If $F \in \Omega(\lambda)$ with $\lambda \le 1/2$ is continuous on
`Metric.closedBall (0 : ℂ) 1`, then $F$ is injective on `Metric.closedBall (0 : ℂ) 1`. -/
theorem injOn_closedBall_of_inOmegaAnalytic {lam : ℝ} {F : ℂ → ℂ} (hF : InOmegaAnalytic lam F)
    (hlam : lam ≤ 1 / 2) (hcont : ContinuousOn F (closedBall (0 : ℂ) 1)) :
    InjOn F (closedBall (0 : ℂ) 1) := by
  have hFD := (inOmegaAnalytic_iff.mp hF).2.1.differentiableOn
  intro z₁ hz₁ z₂ hz₂ heq
  by_contra hne
  set γ : ℝ → ℂ := fun t ↦ ((1 - t : ℝ) : ℂ) * z₁ + (t : ℂ) * z₂
  set φ : ℝ → ℝ := fun t ↦ (F (γ t) / (z₂ - z₁)).re
  have hγ_maps : MapsTo γ (Icc (0 : ℝ) 1) (closedBall (0 : ℂ) 1) := fun t ht ↦ by
    have h := (convex_closedBall (0 : ℂ) 1) hz₁ hz₂ (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel 1 t)
    simpa [γ, Complex.real_smul] using h
  have hγ_cont : Continuous γ := by
    dsimp only [γ]
    fun_prop
  have hφ_cont : ContinuousOn φ (Icc (0 : ℝ) 1) :=
    Complex.continuous_re.comp_continuousOn
      ((hcont.comp hγ_cont.continuousOn hγ_maps).div_const (z₂ - z₁))
  have hφ_deriv (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt φ (deriv F (γ t)).re t := by
    have hγ_ball : γ t ∈ ball (0 : ℂ) 1 :=
      openSegment_mem_ball_of_mem_closedBall hz₁ hz₂ hne ht
    have hF_at : HasDerivAt F (deriv F (γ t)) (γ t) :=
      (hFD.differentiableAt (isOpen_ball.mem_nhds hγ_ball)).hasDerivAt
    have hγ_at : HasDerivAt γ (z₂ - z₁) t := by
      dsimp only [γ]
      have h1 := ((hasDerivAt_id t).const_sub 1).ofReal_comp.mul_const z₁
      have h2 := (hasDerivAt_id t).ofReal_comp.mul_const z₂
      refine (h1.add h2).congr_deriv ?_
      push_cast
      ring
    have hcomp : HasDerivAt (fun s : ℝ ↦ F (γ s) / (z₂ - z₁)) (deriv F (γ t)) t := by
      refine ((hF_at.comp t hγ_at).div_const (z₂ - z₁)).congr_deriv ?_
      exact mul_div_cancel_right₀ _ (sub_ne_zero.mpr (Ne.symm hne))
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hcomp
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun t ↦ (deriv F (γ t)).re)
    zero_lt_one hφ_cont hφ_deriv
  have hc_ball : γ c ∈ ball (0 : ℂ) 1 :=
    openSegment_mem_ball_of_mem_closedBall hz₁ hz₂ hne hc
  have hpos : 0 < (deriv F (γ c)).re :=
    (one_sub_norm_le_re_deriv_of_inOmegaAnalytic hF hlam hc_ball).2
  have hφ01 : φ 1 - φ 0 = 0 := by
    dsimp only [φ, γ]
    simp [heq]
  rw [hφ01, zero_div] at hslope
  linarith

/-- **Theorem 2.7 (`\label{th8}`, boundary univalence of $f \in \Omega_{\mathcal{H}}^0(\lambda)$
for $\lambda \le 1/2$, `main.tex:302-304, 329-339`):**
If $f = h + \overline{g} \in \Omega_{\mathcal{H}}^0(\lambda)$ with $\lambda \le 1/2$ and $h, g$
are continuous on `Metric.closedBall (0 : ℂ) 1`, then $f = h + \overline{g}$ is injective on
`Metric.closedBall (0 : ℂ) 1` and on the unit circle `Metric.sphere (0 : ℂ) 1`. -/
theorem injOn_closedBall_add_conj_of_inOmegaHarmonicZero {lam : ℝ} {h g : ℂ → ℂ}
    (hf : InOmegaHarmonicZero lam (fun z ↦ h z + conj (g z))) (hlam : lam ≤ 1 / 2)
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hg : DifferentiableOn ℂ g (ball 0 1))
    (hg0 : g 0 = 0) (hh_cont : ContinuousOn h (closedBall 0 1))
    (hg_cont : ContinuousOn g (closedBall 0 1)) :
    InjOn (fun z ↦ h z + conj (g z)) (closedBall (0 : ℂ) 1) ∧
      InjOn (fun z ↦ h z + conj (g z)) (sphere (0 : ℂ) 1) := by
  have hslice :=
    (inOmegaHarmonicZero_add_conj_iff_forall_analyticSlice hh hg hg0).mp hf
  have hana : IsStableAnalyticUnivalentOn h g (closedBall (0 : ℂ) 1) := by
    rw [isStableAnalyticUnivalentOn_iff]
    intro ζ hζ
    refine injOn_closedBall_of_inOmegaAnalytic (hslice ζ hζ) hlam ?_
    rw [analyticSlice_def]
    exact hh_cont.add (continuousOn_const.mul hg_cont)
  have hharm : IsStableHarmonicUnivalentOn h g (closedBall (0 : ℂ) 1) :=
    (isStableHarmonicUnivalentOn_iff_isStableAnalyticUnivalentOn h g
      (closedBall (0 : ℂ) 1)).mpr hana
  rw [isStableHarmonicUnivalentOn_iff] at hharm
  have hinj : InjOn (fun z ↦ h z + conj (g z)) (closedBall (0 : ℂ) 1) := by
    simpa [harmonicSlice_def] using hharm 1 norm_one
  exact ⟨hinj, hinj.mono sphere_subset_closedBall⟩

private lemma exists_continuousOn_closedBall_extension_of_lipschitz {u : ℂ → ℂ} {K : NNReal}
    (hu : LipschitzOnWith K u (ball (0 : ℂ) 1)) :
    ∃ uExt : ℂ → ℂ, EqOn uExt u (ball (0 : ℂ) 1) ∧ ContinuousOn uExt (closedBall (0 : ℂ) 1) := by
  have hcl : closedBall (0 : ℂ) 1 = closure (ball (0 : ℂ) 1) :=
    (closure_ball (0 : ℂ) one_ne_zero).symm
  have htend : ∀ x ∈ closedBall (0 : ℂ) 1, ∃ y : ℂ, Tendsto u (𝓝[ball (0 : ℂ) 1] x) (𝓝 y) := by
    intro x hx
    rw [hcl, mem_closure_iff_nhdsWithin_neBot] at hx
    have : (𝓝[ball (0 : ℂ) 1] x).NeBot := hx
    refine CompleteSpace.complete (Metric.cauchy_iff.mpr ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩)
    set δ : ℝ := ε / (2 * ((K : ℝ) + 1))
    have hδ : 0 < δ := by positivity
    refine ⟨u '' (ball (0 : ℂ) 1 ∩ ball x δ),
      Filter.image_mem_map (inter_mem_nhdsWithin (ball (0 : ℂ) 1) (ball_mem_nhds x hδ)), ?_⟩
    rintro _ ⟨w₁, ⟨hw₁b, hw₁x⟩, rfl⟩ _ ⟨w₂, ⟨hw₂b, hw₂x⟩, rfl⟩
    have hdist_w : dist w₁ w₂ < 2 * δ := by
      have h1 := mem_ball.mp hw₁x; have h2 := mem_ball.mp hw₂x
      linarith [dist_triangle w₁ x w₂, dist_comm x w₂]
    have hlip := hu.dist_le_mul w₁ hw₁b w₂ hw₂b
    have hK_lt : (K : ℝ) * (2 * δ) < ε := by
      have hpos : 0 < (K : ℝ) + 1 := by positivity
      have hmul : (K : ℝ) * (2 * δ) = ε * ((K : ℝ) / ((K : ℝ) + 1)) := by
        dsimp only [δ]; field_simp
      rw [hmul]
      exact (mul_lt_mul_of_pos_left ((div_lt_one hpos).mpr (by linarith)) hε).trans_eq (mul_one ε)
    exact hlip.trans_lt ((mul_le_mul_of_nonneg_left hdist_w.le K.coe_nonneg).trans_lt hK_lt)
  exact ⟨extendFrom (ball (0 : ℂ) 1) u,
    fun z hz ↦ extendFrom_eq (subset_closure hz) (hu.continuousOn.continuousWithinAt hz),
    continuousOn_extendFrom hcl.le htend⟩

private noncomputable def wirtingerRealLinearEquiv {a b : ℂ} (hab : ‖b‖ < ‖a‖) :
    ℂ ≃L[ℝ] ℂ := by
  let d : ℝ := ‖a‖ ^ 2 - ‖b‖ ^ 2
  have hd_pos : 0 < d := by dsimp only [d]; nlinarith [norm_nonneg a, norm_nonneg b]
  let fwd : ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) a).restrictScalars ℝ +
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) b).restrictScalars ℝ).comp
        Complex.conjCLE.toContinuousLinearMap
  let inv : ℂ →L[ℝ] ℂ :=
    ((d⁻¹ : ℝ) • ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (conj a)).restrictScalars ℝ -
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) b).restrictScalars ℝ).comp
        Complex.conjCLE.toContinuousLinearMap))
  have hnorma : a * conj a = ((‖a‖ : ℂ) ^ 2) := by
    rw [mul_conj, normSq_eq_norm_sq, ofReal_pow]
  have hnormb : b * conj b = ((‖b‖ : ℂ) ^ 2) := by
    rw [mul_conj, normSq_eq_norm_sq, ofReal_pow]
  have hfwd_apply (v : ℂ) : fwd v = v * a + conj v * b := by simp [fwd]
  have hinv_apply (w : ℂ) : inv w = ((d⁻¹ : ℝ) : ℂ) * (w * conj a - conj w * b) := by
    simp [inv, Complex.real_smul]
  refine ContinuousLinearEquiv.equivOfInverse fwd inv ?_ ?_
  · intro v
    rw [hinv_apply, hfwd_apply, map_add, map_mul, map_mul, Complex.conj_conj]
    have hcancel : (v * a + conj v * b) * conj a - (conj v * conj a + v * conj b) * b =
        ((d : ℝ) : ℂ) * v := by
      dsimp only [d]; push_cast; rw [← hnorma, ← hnormb]; ring
    rw [hcancel, ← mul_assoc, ← ofReal_mul, inv_mul_cancel₀ hd_pos.ne', ofReal_one, one_mul]
  · intro w
    rw [hfwd_apply, hinv_apply, map_mul, conj_ofReal, map_sub, map_mul, map_mul,
      Complex.conj_conj, Complex.conj_conj]
    have hcancel :
        ((d⁻¹ : ℝ) : ℂ) * (w * conj a - conj w * b) * a +
        ((d⁻¹ : ℝ) : ℂ) * (conj w * a - w * conj b) * b =
        (((d⁻¹ : ℝ) : ℂ) * ((d : ℝ) : ℂ)) * w := by
      dsimp only [d]; push_cast; rw [← hnorma, ← hnormb]; ring
    rw [hcancel, ← ofReal_mul, inv_mul_cancel₀ hd_pos.ne', ofReal_one, one_mul]

private lemma isOpen_image_ball_of_inOmegaHarmonicZero {lam : ℝ} {f : ℂ → ℂ}
    (hf : InOmegaHarmonicZero lam f) (hlam : lam ≤ 1 / 2) :
    IsOpen (f '' ball (0 : ℂ) 1) := by
  have hharm := (inOmegaHarmonicZero_iff.mp hf).2.1.isNormalizedHarmonic.harmonicOnNhd
  set h := harmonicAnalyticPart f; set g := harmonicCoanalyticPart f
  have hh := differentiableOn_harmonicAnalyticPart hharm
  have hg := differentiableOn_harmonicCoanalyticPart hharm
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  have hlt : ‖deriv g z‖ < ‖deriv h z‖ := by
    have hlb := (norm_deriv_harmonicParts_bounds_of_inOmegaHarmonicZero hf hz).1
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hlam_pos := (inOmegaHarmonicZero_iff.mp hf).1
    nlinarith [norm_nonneg z]
  have hh_strict : HasStrictDerivAt h (deriv h z) z :=
    (hh.analyticAt (isOpen_ball.mem_nhds hz)).hasStrictDerivAt
  have hg_strict : HasStrictDerivAt g (deriv g z) z :=
    (hg.analyticAt (isOpen_ball.mem_nhds hz)).hasStrictDerivAt
  have hconj_strict :=
    (Complex.conjCLE.toContinuousLinearMap.hasStrictFDerivAt (x := g z)).comp z
      (hg_strict.hasStrictFDerivAt.restrictScalars ℝ)
  have hsum_strict : HasStrictFDerivAt (fun w : ℂ ↦ h w + conj (g w))
      (wirtingerRealLinearEquiv (a := deriv h z) (b := conj (deriv g z))
        (by simpa only [norm_conj] using hlt) : ℂ →L[ℝ] ℂ) z := by
    refine ((hh_strict.hasStrictFDerivAt.restrictScalars ℝ).add hconj_strict).congr_fderiv ?_
    ext v; simp [wirtingerRealLinearEquiv, map_mul]
  have hf_strict : HasStrictFDerivAt f
      (wirtingerRealLinearEquiv (a := deriv h z) (b := conj (deriv g z))
        (by simpa only [norm_conj] using hlt) : ℂ →L[ℝ] ℂ) z :=
    hsum_strict.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦
        harmonicAnalyticPart_add_conj_harmonicCoanalyticPart hharm hw)
  rw [← hf_strict.map_nhds_eq_of_equiv, Filter.mem_map]
  exact Filter.mem_of_superset (isOpen_ball.mem_nhds hz) (Set.subset_preimage_image f _)

/-- **Theorem 2.7 (`\label{th8}`, unified boundary-curve statement, `main.tex:302-339`):**
For every $f \in \Omega_{\mathcal{H}}^0(\lambda)$ with $\lambda \le 1/2$, there exists a
continuous extension `fExt` of $f$ to `Metric.closedBall (0 : ℂ) 1` agreeing with $f$ on
`Metric.ball (0 : ℂ) 1` that is continuous and injective on `Metric.closedBall (0 : ℂ) 1`, such
that $f(\mathbb{D})$ is open and connected with boundary `fExt '' Metric.sphere (0 : ℂ) 1`, and
$\theta \mapsto \mathrm{fExt}(e^{i\theta})$ has bounded variation on $[0, 2\pi]$ at most
$2\pi(1 + 2\lambda)$. -/
theorem exists_continuousOn_closedBall_jordanBoundary_of_inOmegaHarmonicZero {lam : ℝ}
    {f : ℂ → ℂ} (hf : InOmegaHarmonicZero lam f) (hlam : lam ≤ 1 / 2) :
    ∃ fExt : ℂ → ℂ,
      EqOn fExt f (ball (0 : ℂ) 1) ∧
      ContinuousOn fExt (closedBall (0 : ℂ) 1) ∧
      InjOn fExt (closedBall (0 : ℂ) 1) ∧
      IsOpen (f '' ball (0 : ℂ) 1) ∧
      IsConnected (f '' ball (0 : ℂ) 1) ∧
      frontier (f '' ball (0 : ℂ) 1) = fExt '' sphere (0 : ℂ) 1 ∧
      BoundedVariationOn (fun θ : ℝ ↦ fExt (Complex.exp ((θ : ℂ) * I)))
        (Icc 0 (2 * Real.pi)) ∧
      eVariationOn (fun θ : ℝ ↦ fExt (Complex.exp ((θ : ℂ) * I))) (Icc 0 (2 * Real.pi)) ≤
        ENNReal.ofReal ((1 + 2 * lam) * (2 * Real.pi)) := by
  have hlam_pos := (inOmegaHarmonicZero_iff.mp hf).1
  have hharm := (inOmegaHarmonicZero_iff.mp hf).2.1.isNormalizedHarmonic.harmonicOnNhd
  set h := harmonicAnalyticPart f; set g := harmonicCoanalyticPart f
  have hh := differentiableOn_harmonicAnalyticPart hharm
  have hg := differentiableOn_harmonicCoanalyticPart hharm
  have hg0 : g 0 = 0 := harmonicCoanalyticPart_zero f
  have hK_nonneg : 0 ≤ 1 + 2 * lam := by linarith
  have hlip_h : LipschitzOnWith (Real.toNNReal (1 + 2 * lam)) h (ball (0 : ℂ) 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_
    rw [Real.coe_toNNReal _ hK_nonneg, dist_eq_norm, dist_eq_norm]
    exact Convex.norm_image_sub_le_of_norm_deriv_le
      (fun w hw ↦ hh.differentiableAt (isOpen_ball.mem_nhds hw))
      (fun w hw ↦ by
        have hb := (norm_deriv_harmonicParts_bounds_of_inOmegaHarmonicZero hf hw).2
        have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
        nlinarith [norm_nonneg (deriv g w)]) (convex_ball 0 1) hz₂ hz₁
  have hlip_g : LipschitzOnWith (Real.toNNReal (1 + 2 * lam)) g (ball (0 : ℂ) 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_
    rw [Real.coe_toNNReal _ hK_nonneg, dist_eq_norm, dist_eq_norm]
    exact Convex.norm_image_sub_le_of_norm_deriv_le
      (fun w hw ↦ hg.differentiableAt (isOpen_ball.mem_nhds hw))
      (fun w hw ↦ by
        have hb := (norm_deriv_harmonicParts_bounds_of_inOmegaHarmonicZero hf hw).2
        have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
        nlinarith [norm_nonneg (deriv h w)]) (convex_ball 0 1) hz₂ hz₁
  obtain ⟨hExt, hhExt_eq, hhExt_cont⟩ :=
    exists_continuousOn_closedBall_extension_of_lipschitz hlip_h
  obtain ⟨gExt, hgExt_eq, hgExt_cont⟩ :=
    exists_continuousOn_closedBall_extension_of_lipschitz hlip_g
  let fExt : ℂ → ℂ := fun z ↦ hExt z + conj (gExt z)
  have hfExt_eq : EqOn fExt f (ball (0 : ℂ) 1) := fun z hz ↦ by
    dsimp only [fExt]
    rw [hhExt_eq hz, hgExt_eq hz, harmonicAnalyticPart_add_conj_harmonicCoanalyticPart hharm hz]
  have hfExt_cont : ContinuousOn fExt (closedBall (0 : ℂ) 1) :=
    hhExt_cont.add (Complex.continuous_conj.comp_continuousOn hgExt_cont)
  have hhExt_diff : DifferentiableOn ℂ hExt (ball (0 : ℂ) 1) := hh.congr fun z hz ↦ hhExt_eq hz
  have hgExt_diff : DifferentiableOn ℂ gExt (ball (0 : ℂ) 1) := hg.congr fun z hz ↦ hgExt_eq hz
  have hgExt0 : gExt 0 = 0 := by rw [hgExt_eq (mem_ball_self one_pos), hg0]
  have hfExt_mem : InOmegaHarmonicZero lam fExt := by
    rw [inOmegaHarmonicZero_add_conj_iff hhExt_diff hgExt_diff hgExt0]
    have hdh : EqOn (deriv hExt) (deriv h) (ball (0 : ℂ) 1) := fun z hz ↦
      Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hhExt_eq)
    have hdg : EqOn (deriv gExt) (deriv g) (ball (0 : ℂ) 1) := fun z hz ↦
      Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hgExt_eq)
    have h0 := mem_ball_self (x := (0 : ℂ)) one_pos
    have hhf := (inOmegaHarmonicZero_iff.mp hf).2.1
    have hha := hhf.isNormalizedHarmonic.isNormalizedAnalytic_harmonicAnalyticPart
    refine ⟨hlam_pos,
      isNormalizedAnalytic_iff.mpr ⟨hhExt_diff, by rw [hhExt_eq h0]; exact hha.map_zero,
        by rw [hdh h0]; exact hha.deriv_zero⟩,
      by rw [hdg h0]; exact hhf.deriv_harmonicCoanalyticPart_zero, fun z hz ↦ ?_⟩
    rw [hhExt_eq hz, hdh hz, hgExt_eq hz, hdg hz]
    exact (inOmegaHarmonicZero_iff.mp hf).2.2 z hz
  have hinj : InjOn fExt (closedBall (0 : ℂ) 1) :=
    (injOn_closedBall_add_conj_of_inOmegaHarmonicZero hfExt_mem hlam hhExt_diff hgExt_diff
      hgExt0 hhExt_cont hgExt_cont).1
  have hbv := boundedVariationOn_boundaryCurve_of_inOmegaHarmonicZero hfExt_mem hfExt_cont
  have hopen : IsOpen (f '' ball (0 : ℂ) 1) := isOpen_image_ball_of_inOmegaHarmonicZero hf hlam
  have hconn : IsConnected (f '' ball (0 : ℂ) 1) :=
    ((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self one_pos⟩).image f
      (lipschitzOnWith_ball_of_inOmegaHarmonicZero hf).continuousOn
  have hfront : frontier (f '' ball (0 : ℂ) 1) = fExt '' sphere (0 : ℂ) 1 := by
    have himg : f '' ball (0 : ℂ) 1 = fExt '' ball (0 : ℂ) 1 := (Set.image_congr hfExt_eq).symm
    have hcl_ball : closure (ball (0 : ℂ) 1) = closedBall (0 : ℂ) 1 :=
      closure_ball (0 : ℂ) one_ne_zero
    have hcl_eq : closure (f '' ball (0 : ℂ) 1) = fExt '' closedBall (0 : ℂ) 1 := by
      apply Set.Subset.antisymm
      · exact closure_minimal (himg ▸ Set.image_mono ball_subset_closedBall)
          ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hfExt_cont).isClosed
      · calc
          fExt '' closedBall (0 : ℂ) 1 = fExt '' closure (ball (0 : ℂ) 1) := by rw [hcl_ball]
          _ ⊆ closure (fExt '' ball (0 : ℂ) 1) := (hcl_ball.symm ▸ hfExt_cont).image_closure
          _ = closure (f '' ball (0 : ℂ) 1) := by rw [himg]
    rw [frontier, hcl_eq, hopen.interior_eq, himg,
      ← Set.inter_eq_right.mpr ball_subset_closedBall,
      ← Set.InjOn.image_sdiff hinj, closedBall_sdiff_ball]
  exact ⟨fExt, hfExt_eq, hfExt_cont, hinj, hopen, hconn, hfront, hbv.1, hbv.2⟩

/-- **Remark 2.2 (`main.tex:341-343`):**
For $\lambda \le 1/2$, any $f \in \Omega_{\mathcal{H}}^0(\lambda)$ maps `Metric.ball (0 : ℂ) 1`
into `Metric.ball (0 : ℂ) (3 / 2) ⊆ Metric.ball (0 : ℂ) 2`, and the planar Lebesgue measure of
$f(\mathbb{D})$ is bounded by $4\pi$. -/
theorem image_subset_ball_and_volume_le_of_inOmegaHarmonicZero {lam : ℝ} {f : ℂ → ℂ}
    (hf : InOmegaHarmonicZero lam f) (hlam : lam ≤ 1 / 2) :
    f '' ball (0 : ℂ) 1 ⊆ ball (0 : ℂ) (3 / 2) ∧
      f '' ball (0 : ℂ) 1 ⊆ ball (0 : ℂ) 2 ∧
      volume (f '' ball (0 : ℂ) 1) ≤ ENNReal.ofReal (4 * Real.pi) := by
  have hlam_pos := (inOmegaHarmonicZero_iff.mp hf).1
  have hsub32 : f '' ball (0 : ℂ) 1 ⊆ ball (0 : ℂ) (3 / 2) := by
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_ball_zero_iff] at hz ⊢
    have hb := (norm_bounds_of_inOmegaHarmonicZero hf (mem_ball_zero_iff.mpr hz)).2
    have hpow : ‖z‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg z) hz (by decide)
    nlinarith
  have hsub2 : f '' ball (0 : ℂ) 1 ⊆ ball (0 : ℂ) 2 :=
    hsub32.trans (ball_subset_ball (by norm_num))
  refine ⟨hsub32, hsub2, ?_⟩
  calc
    volume (f '' ball (0 : ℂ) 1) ≤ volume (ball (0 : ℂ) 2) := measure_mono hsub2
    _ = ENNReal.ofReal 2 ^ 2 * (NNReal.pi : ℝ≥0∞) := Complex.volume_ball 0 2
    _ = ENNReal.ofReal (4 * Real.pi) := by
      have hpi : ((NNReal.pi : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
        rw [ENNReal.coe_nnreal_eq]
        rfl
      rw [← ENNReal.ofReal_pow (by norm_num), hpi, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num

end Papers.arxiv_2406_13311

end
