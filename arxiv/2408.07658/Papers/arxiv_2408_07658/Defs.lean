module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richárd Grünwald, Zsolt Páles, "Comparison
   of Gini means with fixed number of variables", arXiv:2408.07658,
   https://arxiv.org/abs/2408.07658v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.OrdConnected

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Basic Properties of Gini Means

This module develops, under standard Lean axioms, the foundational definitions, analytical
identities, and interval-infimum properties for the global comparison problem of $n$-variable
Gini means on subintervals of $(0, \infty)$, following Richárd Grünwald and Zsolt Páles,
*Comparison of Gini means with fixed number of variables* (`arXiv:2408.07658v1`).

## Main declarations

* `Papers.arxiv_2408_07658.giniMean`: the $n$-variable Gini mean $G_{p,q}^{[n]}(x_1, \dots, x_n)$
  for $(p, q) \in \mathbb{R}^2$ and positive arguments.
* `Papers.arxiv_2408_07658.giniChi`: the auxiliary comparison generator $\chi_{p,q}(t)$.
* `Papers.arxiv_2408_07658.giniLambda`, `Papers.arxiv_2408_07658.giniMu`: the auxiliary
  two-parameter functions $\lambda(u, v)$ and $\mu(u, v)$ appearing in two-variable Gini mean
  comparisons on unbounded or zero-infimum intervals.
* `Papers.arxiv_2408_07658.giniCompSet`, `Papers.arxiv_2408_07658.giniCompSetInf`: the
  $n$-variable comparison relation $\Gamma_n(I)$ and its intersection $\Gamma_\infty(I)$ over
  $n \ge 1$.
* `Papers.arxiv_2408_07658.intervalRpow`, `Papers.arxiv_2408_07658.relComp`: elementwise real
  powers $I^\tau$ of subsets of $\mathbb{R}$ and relational composition $R \circ S$.
* `Papers.arxiv_2408_07658.rel_giniMean_iff_sum_giniChi`: characterization of comparisons
  between $t > 0$ and $G_{p,q}^{[n]}(x)$ via the sign of $\sum_i \chi_{p,q}(x_i / t)$.
* `Papers.arxiv_2408_07658.giniMean_symm_params`, `Papers.arxiv_2408_07658.giniMean_homog`,
  `Papers.arxiv_2408_07658.contDiffOn_giniMean`, `Papers.arxiv_2408_07658.giniMean_mul_params`:
  parameter symmetry, strict mean bounds, homogeneity, $C^\infty$ smoothness, permutation
  invariance, and power-rescaling identities for Gini means.
* `Papers.arxiv_2408_07658.giniMean_mono_params`,
  `Papers.arxiv_2408_07658.continuous_giniMean_params`: coordinatewise parameter monotonicity and
  joint parameter continuity via integral representations.
* Positive-subinterval order-connectedness and `sInf` identities for $t \cdot I$, $I^\tau$,
  $I^{-1}$, $I \cdot J$, and $I \cdot I^{-1}$.

## Source correspondence

* Section 1, Definition of $G_{p,q}^{[n]}$ and Theorem 1: `giniMean`,
  `giniMean_symm_params`, `giniMean_pos`, `sInf_range_le_giniMean`, `giniMean_le_sSup_range`,
  `sInf_range_lt_giniMean_and_lt_sSup_range`, `giniMean_homog`, `contDiffOn_giniMean`,
  `continuousOn_giniMean`, `giniMean_comp_perm`, `giniMean_mul_params`.
* Section 2, Definitions of $\Gamma_n(I)$, $\Gamma_\infty(I)$, $\lambda$, $\mu$, $\chi_{p,q}$, and
  Lemma 3: `giniCompSet`, `giniCompSetInf`, `giniLambda`, `giniMu`, `giniChi`,
  `lt_giniMean_iff_sum_giniChi_pos`, `le_giniMean_iff_sum_giniChi_nonneg`,
  `eq_giniMean_iff_sum_giniChi_eq_zero`, `giniMean_le_iff_sum_giniChi_nonpos`,
  `giniMean_lt_iff_sum_giniChi_neg`, `rel_giniMean_iff_sum_giniChi`.
* Section 3, Interval notations and infimum identities preceding Theorem 5: `intervalRpow`,
  `relComp`, `ordConnected_smul`, `ordConnected_inv`, `ordConnected_intervalRpow`,
  `ordConnected_mul`, `sInf_smul_pos`, `sInf_intervalRpow_pos`, `sInf_mul_pos`,
  `sInf_inv_of_bddAbove`, `sInf_inv_of_not_bddAbove`, `sInf_mul_inv_eq_div`,
  `sInf_mul_inv_eq_zero_iff`, `sInf_mul_inv_nonneg`, `sInf_mul_inv_le_one`,
  `intervalRpow_mul_inv`.

## Formalization Notes

None.
-/

public section

open scoped ContDiff Pointwise

namespace Papers.arxiv_2408_07658

/-! ### Core definitions -/

/-- The $n$-variable Gini mean $G_{p,q}^{[n]}(x_1, \dots, x_n)$ associated with parameters
$(p, q) \in \mathbb{R}^2$, defined by
$((x_1^p + \dots + x_n^p) / (x_1^q + \dots + x_n^q))^{1/(p-q)}$ for $p \ne q$ and
$\exp((x_1^p \ln x_1 + \dots + x_n^p \ln x_n) / (x_1^p + \dots + x_n^p))$ for $p = q$. -/
noncomputable def giniMean (n : ℕ) (p q : ℝ) (x : Fin n → ℝ) : ℝ :=
  if p = q then Real.exp ((∑ i, x i ^ p * Real.log (x i)) / ∑ i, x i ^ p)
  else ((∑ i, x i ^ p) / ∑ i, x i ^ q) ^ (1 / (p - q))

/-- The auxiliary comparison generator $\chi_{p,q}(t)$, equal to $t^p \ln t$ when $p = q$ and
$(t^p - t^q) / (p - q)$ when $p \ne q$. -/
noncomputable def giniChi (p q : ℝ) (t : ℝ) : ℝ :=
  if p = q then t ^ p * Real.log t else (t ^ p - t ^ q) / (p - q)

/-- The auxiliary function $\lambda(u, v)$ equal to $\min(u, v)$ when $u, v \ge 0$, $\max(u, v)$
when $u, v \le 0$, and $0$ when $u v < 0$. -/
noncomputable def giniLambda (u v : ℝ) : ℝ :=
  if 0 ≤ u ∧ 0 ≤ v then min u v else if u ≤ 0 ∧ v ≤ 0 then max u v else 0

/-- The auxiliary function $\mu(u, v)$ equal to $\mathrm{sign}(u)$ when $u = v$ and
$(|u| - |v|) / (u - v)$ when $u \ne v$. -/
noncomputable def giniMu (u v : ℝ) : ℝ :=
  if u = v then Real.sign u else (|u| - |v|) / (u - v)

/-- The $n$-variable Gini mean comparison set $\Gamma_n(I)$ consisting of all parameter pairs
$((r, s), (p, q)) \in \mathbb{R}^2 \times \mathbb{R}^2$ such that
$G_{r,s}^{[n]}(x) \le G_{p,q}^{[n]}(x)$ for every $x \in I^n$. -/
def giniCompSet (n : ℕ) (I : Set ℝ) : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  { param | ∀ x : Fin n → ℝ, (∀ i, x i ∈ I) →
      giniMean n param.1.1 param.1.2 x ≤ giniMean n param.2.1 param.2.2 x }

/-- The infinite-variable Gini mean comparison set
$\Gamma_\infty(I) = \bigcap_{n \ge 1} \Gamma_n(I)$ consisting of parameter pairs comparable across
all positive numbers of variables on $I$. -/
def giniCompSetInf (I : Set ℝ) : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  ⋂ (n : ℕ) (_ : 1 ≤ n), giniCompSet n I

/-- Elementwise real power $I^\tau = \{x^\tau \mid x \in I\}$ of a subset
$I \subseteq \mathbb{R}$. -/
noncomputable def intervalRpow (I : Set ℝ) (τ : ℝ) : Set ℝ :=
  (fun x : ℝ ↦ x ^ τ) '' I

/-- Relational composition
$R \circ S = \{(a, c) \mid \exists b,\, (a, b) \in R \land (b, c) \in S\}$ of two binary relations
represented as sets of pairs. -/
def relComp {α β γ : Type*} (R : Set (α × β)) (S : Set (β × γ)) : Set (α × γ) :=
  { p | ∃ b, (p.1, b) ∈ R ∧ (b, p.2) ∈ S }

/-! ### Private positivity helpers -/

private theorem fin_nonempty_of_one_le {n : ℕ} (hn : 1 ≤ n) : Nonempty (Fin n) :=
  ⟨⟨0, hn⟩⟩

private theorem sum_rpow_pos {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (p : ℝ) :
    0 < ∑ i, x i ^ p :=
  Finset.sum_pos (fun i _ ↦ Real.rpow_pos_of_pos (hx i) p) ⟨⟨0, hn⟩, Finset.mem_univ _⟩

/-! ### Basic unfolding and piecewise API for `giniMean` -/

/-- Definitional unfolding of `giniMean`. -/
theorem giniMean_def (n : ℕ) (p q : ℝ) (x : Fin n → ℝ) :
    giniMean n p q x =
      if p = q then Real.exp ((∑ i, x i ^ p * Real.log (x i)) / ∑ i, x i ^ p)
      else ((∑ i, x i ^ p) / ∑ i, x i ^ q) ^ (1 / (p - q)) := by
  rfl

/-- Diagonal formula for the Gini mean $G_{p,p}^{[n]}(x)$. -/
@[simp, grind =]
theorem giniMean_eq_self (n : ℕ) (p : ℝ) (x : Fin n → ℝ) :
    giniMean n p p x = Real.exp ((∑ i, x i ^ p * Real.log (x i)) / ∑ i, x i ^ p) := by
  simp [giniMean]

/-- Off-diagonal formula for the Gini mean $G_{p,q}^{[n]}(x)$ when $p \ne q$. -/
theorem giniMean_of_ne {n : ℕ} {p q : ℝ} (hpq : p ≠ q) (x : Fin n → ℝ) :
    giniMean n p q x = ((∑ i, x i ^ p) / ∑ i, x i ^ q) ^ (1 / (p - q)) := by
  rw [giniMean, ite_eq_right hpq]

/-- Evaluation of $G_{p,q}^{[n]}$ on a positive constant tuple $(c, \dots, c)$ equals $c$ whenever
$1 \le n$. -/
theorem giniMean_const {n : ℕ} {p q c : ℝ} (hn : 1 ≤ n) (hc : 0 < c) :
    giniMean n p q (fun _ ↦ c) = c := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcp_pos : 0 < c ^ p := Real.rpow_pos_of_pos hc p
  have hcq_pos : 0 < c ^ q := Real.rpow_pos_of_pos hc q
  by_cases hpq : p = q
  · subst hpq
    rw [giniMean_eq_self]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hden : (n : ℝ) * c ^ p ≠ 0 := mul_ne_zero hn_pos.ne' hcp_pos.ne'
    have hfrac : (n : ℝ) * (c ^ p * Real.log c) / ((n : ℝ) * c ^ p) = Real.log c := by
      field_simp
    rw [hfrac, Real.exp_log hc]
  · rw [giniMean_of_ne hpq]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsub : p - q ≠ 0 := sub_ne_zero.mpr hpq
    have hfrac : (n : ℝ) * c ^ p / ((n : ℝ) * c ^ q) = c ^ (p - q) := by
      rw [mul_div_mul_left _ _ hn_pos.ne', ← Real.rpow_sub hc]
    rw [hfrac, ← Real.rpow_mul hc.le, mul_one_div_cancel hsub, Real.rpow_one]

/-- In a single positive variable, $G_{p,q}^{[1]}(x_0) = x_0$. -/
theorem giniMean_one_var {p q : ℝ} {x : Fin 1 → ℝ} (hx : 0 < x 0) :
    giniMean 1 p q x = x 0 := by
  have hxeq : x = fun _ ↦ x 0 := funext fun i ↦ congrArg x (Subsingleton.elim i 0)
  rw [hxeq]
  exact giniMean_const le_rfl hx

/-! ### Basic unfolding, sign, monotonicity, and derivative API for `giniChi` -/

/-- Definitional unfolding of `giniChi`. -/
theorem giniChi_def (p q t : ℝ) :
    giniChi p q t = if p = q then t ^ p * Real.log t else (t ^ p - t ^ q) / (p - q) := by
  rfl

/-- Diagonal formula $\chi_{p,p}(t) = t^p \ln t$. -/
@[simp, grind =]
theorem giniChi_self (p t : ℝ) : giniChi p p t = t ^ p * Real.log t := by
  simp [giniChi]

/-- Off-diagonal formula $\chi_{p,q}(t) = (t^p - t^q) / (p - q)$ when $p \ne q$. -/
theorem giniChi_of_ne {p q : ℝ} (hpq : p ≠ q) (t : ℝ) :
    giniChi p q t = (t ^ p - t ^ q) / (p - q) := by
  rw [giniChi, ite_eq_right hpq]

/-- Parameter symmetry $\chi_{p,q}(t) = \chi_{q,p}(t)$. -/
theorem giniChi_symm (p q t : ℝ) : giniChi p q t = giniChi q p t := by
  by_cases hpq : p = q
  · subst hpq; rfl
  · rw [giniChi_of_ne hpq, giniChi_of_ne (Ne.symm hpq), ← neg_sub (t ^ q) (t ^ p), ← neg_sub q p,
      neg_div_neg_eq]

/-- Normalization $\chi_{p,q}(1) = 0$. -/
@[simp, grind =]
theorem giniChi_one (p q : ℝ) : giniChi p q 1 = 0 := by
  by_cases hpq : p = q
  · subst hpq; simp
  · rw [giniChi_of_ne hpq]; simp

/-- For $t > 0$, $\chi_{p,q}(t) < 0$ if and only if $t < 1$. -/
theorem giniChi_neg_iff {p q t : ℝ} (ht : 0 < t) : giniChi p q t < 0 ↔ t < 1 := by
  wlog hqp : q ≤ p generalizing p q
  · rw [giniChi_symm]
    exact this (le_of_not_ge hqp)
  rcases eq_or_lt_of_le hqp with rfl | hlt
  · rw [giniChi_self]
    have htq : 0 < t ^ q := Real.rpow_pos_of_pos ht q
    constructor
    · intro h
      have hlog : Real.log t < 0 := by
        by_contra hge
        push Not at hge
        exact not_le_of_gt h (mul_nonneg htq.le hge)
      exact (Real.log_neg_iff ht).mp hlog
    · intro ht1
      exact mul_neg_of_pos_of_neg htq ((Real.log_neg_iff ht).mpr ht1)
  · have hsub : 0 < p - q := sub_pos.mpr hlt
    rw [giniChi_of_ne hlt.ne', div_lt_iff₀ hsub, zero_mul, sub_neg]
    constructor
    · intro hpow
      by_contra hge
      push Not at hge
      exact not_le_of_gt hpow (Real.rpow_le_rpow_of_exponent_le hge hlt.le)
    · intro ht1
      exact Real.rpow_lt_rpow_of_exponent_gt ht ht1 hlt

/-- For $t > 0$, $0 < \chi_{p,q}(t)$ if and only if $1 < t$. -/
theorem giniChi_pos_iff {p q t : ℝ} (ht : 0 < t) : 0 < giniChi p q t ↔ 1 < t := by
  wlog hqp : q ≤ p generalizing p q
  · rw [giniChi_symm]
    exact this (le_of_not_ge hqp)
  rcases eq_or_lt_of_le hqp with rfl | hlt
  · rw [giniChi_self]
    have htq : 0 < t ^ q := Real.rpow_pos_of_pos ht q
    exact ⟨fun h ↦ (Real.log_pos_iff ht.le).mp (pos_of_mul_pos_right h htq.le),
      fun h ↦ mul_pos htq (Real.log_pos h)⟩
  · have hsub : 0 < p - q := sub_pos.mpr hlt
    rw [giniChi_of_ne hlt.ne', lt_div_iff₀ hsub, zero_mul, sub_pos]
    constructor
    · intro hpow
      by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hle with rfl | ht1
      · simp at hpow
      · exact not_lt_of_gt hpow (Real.rpow_lt_rpow_of_exponent_gt ht ht1 hlt)
    · intro ht1
      exact Real.rpow_lt_rpow_of_exponent_lt ht1 hlt

/-- For $t > 0$, $\chi_{p,q}(t) = 0$ if and only if $t = 1$. -/
theorem giniChi_eq_zero_iff {p q t : ℝ} (ht : 0 < t) : giniChi p q t = 0 ↔ t = 1 := by
  constructor
  · intro h0
    rcases lt_trichotomy t 1 with hlt | rfl | hgt
    · exact absurd ((giniChi_neg_iff ht).mpr hlt) (by rw [h0]; exact lt_irrefl 0)
    · rfl
    · exact absurd ((giniChi_pos_iff ht).mpr hgt) (by rw [h0]; exact lt_irrefl 0)
  · rintro rfl
    exact giniChi_one p q

/-- For $t > 0$, $0 \le \chi_{p,q}(t)$ if and only if $1 \le t$. -/
theorem giniChi_nonneg_iff {p q t : ℝ} (ht : 0 < t) : 0 ≤ giniChi p q t ↔ 1 ≤ t := by
  rw [← not_lt, giniChi_neg_iff ht, not_lt]

/-- For $t > 0$, $\chi_{p,q}(t) \le 0$ if and only if $t \le 1$. -/
theorem giniChi_nonpos_iff {p q t : ℝ} (ht : 0 < t) : giniChi p q t ≤ 0 ↔ t ≤ 1 := by
  rw [← not_lt, giniChi_pos_iff ht, not_lt]

/-- Continuity of $\chi_{p,q}$ on $(0, \infty)$. -/
theorem continuousOn_giniChi (p q : ℝ) : ContinuousOn (giniChi p q) (Set.Ioi 0) := by
  by_cases hpq : p = q
  · subst hpq
    refine ContinuousOn.congr ?_ (fun t _ ↦ giniChi_self p t)
    exact (continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt hx)).mul
      (Real.continuousOn_log.mono fun x hx ↦ ne_of_gt hx)
  · refine ContinuousOn.congr ?_ (fun t _ ↦ giniChi_of_ne hpq t)
    exact ((continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt hx)).sub
      (continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt hx))).div_const (p - q)

private theorem hasDerivAt_giniChi_self {p t : ℝ} (ht : 0 < t) :
    HasDerivAt (giniChi p p) (t ^ (p - 1) * (p * Real.log t + 1)) t := by
  have hd1 : HasDerivAt (fun u : ℝ ↦ u ^ p) (p * t ^ (p - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hd2 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht.ne'
  have hmul : HasDerivAt (fun u : ℝ ↦ u ^ p * Real.log u)
      (p * t ^ (p - 1) * Real.log t + t ^ p * t⁻¹) t := hd1.mul hd2
  have hval : p * t ^ (p - 1) * Real.log t + t ^ p * t⁻¹ =
      t ^ (p - 1) * (p * Real.log t + 1) := by
    have hpow : t ^ p * t⁻¹ = t ^ (p - 1) := by
      rw [← Real.rpow_neg_one t, ← Real.rpow_add ht, sub_eq_add_neg]
    rw [hpow]
    ring
  rw [hval] at hmul
  exact hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ giniChi_self p u)

private theorem hasDerivAt_giniChi_of_ne {p q t : ℝ} (hpq : p ≠ q) (ht : 0 < t) :
    HasDerivAt (giniChi p q) ((p * t ^ (p - 1) - q * t ^ (q - 1)) / (p - q)) t := by
  have hd1 : HasDerivAt (fun u : ℝ ↦ u ^ p) (p * t ^ (p - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hd2 : HasDerivAt (fun u : ℝ ↦ u ^ q) (q * t ^ (q - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hdiv : HasDerivAt (fun u : ℝ ↦ (u ^ p - u ^ q) / (p - q))
      ((p * t ^ (p - 1) - q * t ^ (q - 1)) / (p - q)) t :=
    (hd1.sub hd2).div_const (p - q)
  exact hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ giniChi_of_ne hpq u)

/-- Differentiability of $\chi_{p,q}$ at every $t > 0$. -/
theorem differentiableAt_giniChi {p q t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ (giniChi p q) t := by
  by_cases hpq : p = q
  · subst hpq
    exact (hasDerivAt_giniChi_self ht).differentiableAt
  · exact (hasDerivAt_giniChi_of_ne hpq ht).differentiableAt

/-- Off-diagonal derivative formula $\chi'_{p,q}(t) = (p t^{p-1} - q t^{q-1}) / (p - q)$ for
$p \ne q$ and $t > 0$. -/
theorem deriv_giniChi_of_ne {p q t : ℝ} (hpq : p ≠ q) (ht : 0 < t) :
    deriv (giniChi p q) t = (p * t ^ (p - 1) - q * t ^ (q - 1)) / (p - q) :=
  (hasDerivAt_giniChi_of_ne hpq ht).deriv

/-- Diagonal derivative formula $\chi'_{p,p}(t) = t^{p-1} (p \ln t + 1)$ for $t > 0$. -/
theorem deriv_giniChi_self {p t : ℝ} (ht : 0 < t) :
    deriv (giniChi p p) t = t ^ (p - 1) * (p * Real.log t + 1) :=
  (hasDerivAt_giniChi_self ht).deriv

/-- Parameter symmetry $\chi'_{p,q}(t) = \chi'_{q,p}(t)$ of the derivative for $t > 0$. -/
theorem deriv_giniChi_symm {p q t : ℝ} (ht : 0 < t) :
    deriv (giniChi p q) t = deriv (giniChi q p) t := by
  by_cases hpq : p = q
  · subst hpq; rfl
  · rw [deriv_giniChi_of_ne hpq ht, deriv_giniChi_of_ne (Ne.symm hpq) ht,
      ← neg_sub (q * t ^ (q - 1)) (p * t ^ (p - 1)), ← neg_sub q p, neg_div_neg_eq]

/-- Normalization $\chi'_{p,q}(1) = 1$. -/
@[simp, grind =]
theorem deriv_giniChi_one (p q : ℝ) : deriv (giniChi p q) 1 = 1 := by
  by_cases hpq : p = q
  · subst hpq
    rw [deriv_giniChi_self zero_lt_one]
    simp
  · rw [deriv_giniChi_of_ne hpq zero_lt_one]
    simp only [Real.one_rpow, mul_one]
    exact div_self (sub_ne_zero.mpr hpq)

/-- Continuity of the derivative $\chi'_{p,q}$ on $(0, \infty)$. -/
theorem continuousOn_deriv_giniChi (p q : ℝ) :
    ContinuousOn (deriv (giniChi p q)) (Set.Ioi 0) := by
  by_cases hpq : p = q
  · subst hpq
    refine ContinuousOn.congr ?_ (fun t ht ↦ @deriv_giniChi_self p t ht)
    exact (continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt hx)).mul
      ((continuousOn_const.mul (Real.continuousOn_log.mono fun x hx ↦ ne_of_gt hx)).add
        continuousOn_const)
  · refine ContinuousOn.congr ?_ (fun t ht ↦ deriv_giniChi_of_ne hpq ht)
    exact ((continuousOn_const.mul (continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt hx))).sub
      (continuousOn_const.mul
        (continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt hx)))).div_const (p - q)

/-- The derivative $\chi'_{p,q}$ has at most one zero on $(0, \infty)$: any two positive critical
points coincide. -/
theorem eq_of_deriv_giniChi_eq_zero {p q u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hdu : deriv (giniChi p q) u = 0) (hdv : deriv (giniChi p q) v = 0) :
    u = v := by
  by_cases hpq : p = q
  · subst hpq
    rw [deriv_giniChi_self hu, mul_eq_zero] at hdu
    rw [deriv_giniChi_self hv, mul_eq_zero] at hdv
    have hu_lin : p * Real.log u + 1 = 0 := hdu.resolve_left (Real.rpow_pos_of_pos hu _).ne'
    have hv_lin : p * Real.log v + 1 = 0 := hdv.resolve_left (Real.rpow_pos_of_pos hv _).ne'
    by_cases hp0 : p = 0
    · subst hp0; linarith
    · have hlog : Real.log u = Real.log v := by
        apply mul_left_cancel₀ hp0
        linarith
      rw [← Real.exp_log hu, ← Real.exp_log hv, hlog]
  · have hsub : p - q ≠ 0 := sub_ne_zero.mpr hpq
    rw [deriv_giniChi_of_ne hpq hu, div_eq_zero_iff] at hdu
    rw [deriv_giniChi_of_ne hpq hv, div_eq_zero_iff] at hdv
    have hu_eq : p * u ^ (p - 1) = q * u ^ (q - 1) :=
      sub_eq_zero.mp (hdu.resolve_right hsub)
    have hv_eq : p * v ^ (p - 1) = q * v ^ (q - 1) :=
      sub_eq_zero.mp (hdv.resolve_right hsub)
    by_cases hp0 : p = 0
    · subst hp0
      simp only [zero_mul, zero_eq_mul] at hu_eq
      rcases hu_eq with rfl | hpow
      · exact absurd rfl hpq
      · exact absurd hpow (Real.rpow_pos_of_pos hu _).ne'
    · have hu_rpow : u ^ (p - q) = q / p := by
        have h1 : u ^ (p - q) = u ^ (p - 1) / u ^ (q - 1) := by
          rw [← Real.rpow_sub hu]
          congr 1; ring
        rw [h1, div_eq_div_iff (Real.rpow_pos_of_pos hu _).ne' hp0]
        linarith
      have hv_rpow : v ^ (p - q) = q / p := by
        have h1 : v ^ (p - q) = v ^ (p - 1) / v ^ (q - 1) := by
          rw [← Real.rpow_sub hv]
          congr 1; ring
        rw [h1, div_eq_div_iff (Real.rpow_pos_of_pos hv _).ne' hp0]
        linarith
      have huv_pow : u ^ (p - q) = v ^ (p - q) := hu_rpow.trans hv_rpow.symm
      have huv_inv := congrArg (fun z : ℝ ↦ z ^ (1 / (p - q))) huv_pow
      rwa [← Real.rpow_mul hu.le, ← Real.rpow_mul hv.le, mul_one_div_cancel hsub,
        Real.rpow_one, Real.rpow_one] at huv_inv

/-- Strict monotonicity of $\chi_{p,q}$ on $(0, \infty)$ when $p q \le 0$. -/
theorem strictMonoOn_giniChi {p q : ℝ} (hpq : p * q ≤ 0) :
    StrictMonoOn (giniChi p q) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (continuousOn_giniChi p q) fun t ht ↦ ?_
  rw [isOpen_Ioi.interior_eq] at ht
  change 0 < t at ht
  wlog hqp : q ≤ p generalizing p q
  · rw [deriv_giniChi_symm ht]
    exact this (by rwa [mul_comm]) (le_of_not_ge hqp)
  rcases eq_or_lt_of_le hqp with rfl | hlt
  · have hq0 : q = 0 := by nlinarith
    subst hq0
    rw [deriv_giniChi_self ht]
    simp only [zero_sub, zero_mul, zero_add, mul_one]
    exact Real.rpow_pos_of_pos ht (-1)
  · rw [deriv_giniChi_of_ne hlt.ne' ht]
    have hsub : 0 < p - q := sub_pos.mpr hlt
    have hq_nonpos : q ≤ 0 := by
      by_contra hq_pos
      push Not at hq_pos
      nlinarith
    have hp_nonneg : 0 ≤ p := by
      by_contra hp_neg
      push Not at hp_neg
      nlinarith
    have htp : 0 < t ^ (p - 1) := Real.rpow_pos_of_pos ht (p - 1)
    have htq : 0 < t ^ (q - 1) := Real.rpow_pos_of_pos ht (q - 1)
    refine div_pos ?_ hsub
    rcases eq_or_lt_of_le hp_nonneg with rfl | hp_pos
    · have hq_neg : q < 0 := hlt
      nlinarith
    · nlinarith

private theorem deriv_nonneg_of_strictMonoOn_giniChi {p q t : ℝ}
    (hmono : StrictMonoOn (giniChi p q) (Set.Ioi 0)) (ht : 0 < t) :
    0 ≤ deriv (giniChi p q) t := by
  refine ge_of_tendsto (differentiableAt_giniChi ht).hasDerivAt.tendsto_slope_zero_right ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  change 0 < h at hh
  have hlt : giniChi p q t < giniChi p q (t + h) :=
    hmono ht (add_pos ht hh) (lt_add_of_pos_right t hh)
  exact smul_nonneg (inv_pos.mpr hh).le (sub_nonneg.mpr hlt.le)

/-- Exact characterization of strict monotonicity of $\chi_{p,q}$ on $(0, \infty)$: the function
$\chi_{p,q}$ is strictly increasing on $(0, \infty)$ if and only if $p q \le 0$. -/
theorem strictMonoOn_giniChi_iff (p q : ℝ) :
    StrictMonoOn (giniChi p q) (Set.Ioi 0) ↔ p * q ≤ 0 := by
  refine ⟨fun hmono ↦ ?_, strictMonoOn_giniChi⟩
  by_contra hpq_pos
  push Not at hpq_pos
  wlog hqp : q ≤ p generalizing p q
  · have hsymm : StrictMonoOn (giniChi q p) (Set.Ioi 0) :=
      fun u hu v hv huv ↦ by simpa only [giniChi_symm] using hmono hu hv huv
    exact this q p hsymm (by rwa [mul_comm]) (le_of_not_ge hqp)
  rcases eq_or_lt_of_le hqp with rfl | hlt
  · have hq_ne : q ≠ 0 := fun h0 ↦ by subst h0; linarith
    let t₀ : ℝ := Real.exp (-2 / q)
    have ht₀ : 0 < t₀ := Real.exp_pos _
    have hnonneg := deriv_nonneg_of_strictMonoOn_giniChi hmono ht₀
    rw [deriv_giniChi_self ht₀] at hnonneg
    have hlin : q * Real.log t₀ + 1 = -1 := by
      simp only [t₀, Real.log_exp]; field_simp; ring
    rw [hlin, mul_neg_one] at hnonneg
    linarith [Real.rpow_pos_of_pos ht₀ (q - 1)]
  · have hsub : 0 < p - q := sub_pos.mpr hlt
    have hp_ne : p ≠ 0 := fun h0 ↦ by subst h0; linarith
    have hqp_pos : 0 < q / p := div_pos_iff.mpr
      (by
        rcases lt_or_gt_of_ne hp_ne with hp_neg | hp_pos
        · exact Or.inr ⟨hlt.trans hp_neg, hp_neg⟩
        · exact Or.inl ⟨by nlinarith, hp_pos⟩)
    let c : ℝ := if 0 < p then (q / p) / 2 else 2 * (q / p)
    have hc_pos : 0 < c := by
      dsimp only [c]; split_ifs <;> positivity
    let t₀ : ℝ := c ^ (1 / (p - q))
    have ht₀ : 0 < t₀ := Real.rpow_pos_of_pos hc_pos _
    have hnonneg := deriv_nonneg_of_strictMonoOn_giniChi hmono ht₀
    rw [deriv_giniChi_of_ne hlt.ne' ht₀] at hnonneg
    have hpow : t₀ ^ (p - 1) = c * t₀ ^ (q - 1) := by
      have h1 : t₀ ^ (p - 1) = t₀ ^ (p - q) * t₀ ^ (q - 1) := by
        rw [← Real.rpow_add ht₀]; congr 1; ring
      have h2 : t₀ ^ (p - q) = c := by
        dsimp only [t₀]
        rw [← Real.rpow_mul hc_pos.le, one_div_mul_cancel hsub.ne', Real.rpow_one]
      rw [h1, h2]
    have htq : 0 < t₀ ^ (q - 1) := Real.rpow_pos_of_pos ht₀ _
    have hpc : p * c < q := by
      dsimp only [c]
      split_ifs with hp_pos
      · have hq_pos : 0 < q := by nlinarith
        have heq : p * (q / p / 2) = q / 2 := by field_simp
        linarith
      · have hp_neg : p < 0 := lt_of_le_of_ne (not_lt.mp hp_pos) hp_ne
        have hq_neg : q < 0 := hlt.trans hp_neg
        have heq : p * (2 * (q / p)) = 2 * q := by field_simp
        linarith
    have hnum_neg : p * t₀ ^ (p - 1) - q * t₀ ^ (q - 1) < 0 := by
      rw [hpow]; nlinarith
    exact not_lt_of_ge hnonneg (div_neg_of_neg_of_pos hnum_neg hsub)

/-! ### Basic unfolding and piecewise API for `giniLambda` and `giniMu` -/

/-- Definitional unfolding of `giniLambda`. -/
theorem giniLambda_def (u v : ℝ) :
    giniLambda u v = if 0 ≤ u ∧ 0 ≤ v then min u v else if u ≤ 0 ∧ v ≤ 0 then max u v else 0 := by
  rfl

/-- On the closed first quadrant $u, v \ge 0$, $\lambda(u, v) = \min(u, v)$. -/
theorem giniLambda_of_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    giniLambda u v = min u v := by
  rw [giniLambda, ite_eq_left ⟨hu, hv⟩]

/-- When $u$ and $v$ have strictly opposite signs ($u v < 0$), $\lambda(u, v) = 0$. -/
theorem giniLambda_of_mul_neg {u v : ℝ} (h : u * v < 0) : giniLambda u v = 0 := by
  have h1 : ¬ (0 ≤ u ∧ 0 ≤ v) := fun ⟨hu, hv⟩ ↦ not_le_of_gt h (mul_nonneg hu hv)
  have h2 : ¬ (u ≤ 0 ∧ v ≤ 0) :=
    fun ⟨hu, hv⟩ ↦ not_le_of_gt h (mul_nonneg_of_nonpos_of_nonpos hu hv)
  rw [giniLambda, ite_eq_right h1, ite_eq_right h2]

/-- On the closed third quadrant $u, v \le 0$, $\lambda(u, v) = \max(u, v)$. -/
theorem giniLambda_of_nonpos {u v : ℝ} (hu : u ≤ 0) (hv : v ≤ 0) :
    giniLambda u v = max u v := by
  by_cases h0 : 0 ≤ u ∧ 0 ≤ v
  · have hu0 : u = 0 := le_antisymm hu h0.1
    have hv0 : v = 0 := le_antisymm hv h0.2
    subst hu0 hv0
    simp [giniLambda]
  · rw [giniLambda, ite_eq_right h0, ite_eq_left ⟨hu, hv⟩]

/-- Symmetry $\lambda(u, v) = \lambda(v, u)$. -/
theorem giniLambda_symm (u v : ℝ) : giniLambda u v = giniLambda v u := by
  simp only [giniLambda, and_comm, min_comm, max_comm]

/-- Definitional unfolding of `giniMu`. -/
theorem giniMu_def (u v : ℝ) :
    giniMu u v = if u = v then Real.sign u else (|u| - |v|) / (u - v) := by
  rfl

/-- Off-diagonal formula $\mu(u, v) = (|u| - |v|) / (u - v)$ when $u \ne v$. -/
theorem giniMu_of_ne {u v : ℝ} (huv : u ≠ v) : giniMu u v = (|u| - |v|) / (u - v) := by
  rw [giniMu, ite_eq_right huv]

/-- Diagonal formula $\mu(u, u) = \mathrm{sign}(u)$. -/
@[simp, grind =]
theorem giniMu_self (u : ℝ) : giniMu u u = Real.sign u := by
  simp [giniMu]

/-- Symmetry $\mu(u, v) = \mu(v, u)$. -/
theorem giniMu_symm (u v : ℝ) : giniMu u v = giniMu v u := by
  by_cases huv : u = v
  · subst huv; rfl
  · rw [giniMu_of_ne huv, giniMu_of_ne (Ne.symm huv), ← neg_sub |v| |u|, ← neg_sub v u,
      neg_div_neg_eq]

/-! ### Basic API for `giniCompSet`, `giniCompSetInf`, `intervalRpow`, and `relComp` -/

/-- Definitional unfolding of `giniCompSet`. -/
theorem giniCompSet_def (n : ℕ) (I : Set ℝ) :
    giniCompSet n I =
      { param | ∀ x : Fin n → ℝ, (∀ i, x i ∈ I) →
          giniMean n param.1.1 param.1.2 x ≤ giniMean n param.2.1 param.2.2 x } := by
  rfl

/-- Membership characterization for $\Gamma_n(I)$. -/
@[simp, grind =]
theorem mem_giniCompSet_iff {n : ℕ} {I : Set ℝ} {param : (ℝ × ℝ) × (ℝ × ℝ)} :
    param ∈ giniCompSet n I ↔
      ∀ x : Fin n → ℝ, (∀ i, x i ∈ I) →
        giniMean n param.1.1 param.1.2 x ≤ giniMean n param.2.1 param.2.2 x := by
  rfl

/-- In one variable on any subset $I \subseteq (0, \infty)$, every pair of Gini means agrees, so
$\Gamma_1(I) = \mathbb{R}^2 \times \mathbb{R}^2$. -/
theorem giniCompSet_one {I : Set ℝ} (hI : I ⊆ Set.Ioi 0) :
    giniCompSet 1 I = Set.univ := by
  ext param
  simp only [mem_giniCompSet_iff, Set.mem_univ, iff_true]
  intro x hx
  have hx0 : 0 < x 0 := hI (hx 0)
  rw [giniMean_one_var hx0, giniMean_one_var hx0]

/-- On any at-most-singleton subset $I \subseteq (0, \infty)$ with $1 \le n$, every $n$-tuple in
$I$ is constant, so $\Gamma_n(I) = \mathbb{R}^2 \times \mathbb{R}^2$. -/
theorem giniCompSet_subsingleton {I : Set ℝ} {n : ℕ} (hI : I ⊆ Set.Ioi 0)
    (hsub : I.Subsingleton) (hn : 1 ≤ n) :
    giniCompSet n I = Set.univ := by
  ext param
  simp only [mem_giniCompSet_iff, Set.mem_univ, iff_true]
  intro x hx
  let i₀ : Fin n := ⟨0, hn⟩
  have hc : 0 < x i₀ := hI (hx i₀)
  have hconst : x = fun _ ↦ x i₀ := funext fun i ↦ hsub (hx i) (hx i₀)
  rw [hconst, giniMean_const hn hc, giniMean_const hn hc]

/-- Definitional unfolding of `giniCompSetInf`. -/
theorem giniCompSetInf_def (I : Set ℝ) :
    giniCompSetInf I = ⋂ (n : ℕ) (_ : 1 ≤ n), giniCompSet n I := by
  rfl

/-- Membership characterization for $\Gamma_\infty(I)$. -/
@[simp, grind =]
theorem mem_giniCompSetInf_iff {I : Set ℝ} {param : (ℝ × ℝ) × (ℝ × ℝ)} :
    param ∈ giniCompSetInf I ↔ ∀ n : ℕ, 1 ≤ n → param ∈ giniCompSet n I := by
  simp [giniCompSetInf]

/-- Definitional unfolding of `intervalRpow`. -/
theorem intervalRpow_def (I : Set ℝ) (τ : ℝ) :
    intervalRpow I τ = (fun x : ℝ ↦ x ^ τ) '' I := by
  rfl

/-- Membership characterization for $I^\tau$. -/
@[simp, grind =]
theorem mem_intervalRpow_iff {I : Set ℝ} {τ y : ℝ} :
    y ∈ intervalRpow I τ ↔ ∃ x ∈ I, x ^ τ = y := by
  rfl

/-- Definitional unfolding of `relComp`. -/
theorem relComp_def {α β γ : Type*} (R : Set (α × β)) (S : Set (β × γ)) :
    relComp R S = { p | ∃ b, (p.1, b) ∈ R ∧ (b, p.2) ∈ S } := by
  rfl

/-- Membership characterization for relational composition $R \circ S$. -/
@[simp, grind =]
theorem mem_relComp_iff {α β γ : Type*} {R : Set (α × β)} {S : Set (β × γ)} {p : α × γ} :
    p ∈ relComp R S ↔ ∃ b, (p.1, b) ∈ R ∧ (b, p.2) ∈ S := by
  rfl

/-! ### Parameter symmetry and comparison with $\chi_{p,q}$ -/

/-- Gini means are symmetric with respect to their parameters:
$G_{p,q}^{[n]}(x) = G_{q,p}^{[n]}(x)$ for $1 \le n$ and positive $x_1, \dots, x_n$. -/
theorem giniMean_symm_params {n : ℕ} (hn : 1 ≤ n) {p q : ℝ} {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) :
    giniMean n p q x = giniMean n q p x := by
  by_cases hpq : p = q
  · subst hpq; rfl
  · rw [giniMean_of_ne hpq, giniMean_of_ne (Ne.symm hpq)]
    have hsp : 0 < ∑ i, x i ^ p := sum_rpow_pos hn hx p
    have hsq : 0 < ∑ i, x i ^ q := sum_rpow_pos hn hx q
    have hinv : (∑ i, x i ^ p) / (∑ i, x i ^ q) = ((∑ i, x i ^ q) / (∑ i, x i ^ p))⁻¹ := by
      rw [inv_div]
    have hexp : -(1 / (p - q)) = 1 / (q - p) := by
      rw [← div_neg, neg_sub]
    rw [hinv, Real.inv_rpow (div_pos hsq hsp).le, ← Real.rpow_neg (div_pos hsq hsp).le, hexp]

private theorem sum_rpow_log_sub {n : ℕ} {q t : ℝ} {x : Fin n → ℝ}
    (ht : 0 < t) (hx : ∀ i, 0 < x i) :
    (∑ i, x i ^ q * Real.log (x i)) - Real.log t * ∑ i, x i ^ q =
      t ^ q * ∑ i, (x i / t) ^ q * Real.log (x i / t) := by
  have htq : t ^ q ≠ 0 := (Real.rpow_pos_of_pos ht q).ne'
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.div_rpow (hx i).le ht.le, Real.log_div (hx i).ne' ht.ne']
  field_simp

private theorem sum_rpow_sub_rpow_mul {n : ℕ} {p q t : ℝ} {x : Fin n → ℝ}
    (hpq : p ≠ q) (ht : 0 < t) (hx : ∀ i, 0 < x i) :
    (∑ i, x i ^ p) - t ^ (p - q) * ∑ i, x i ^ q =
      t ^ p * (p - q) * ∑ i, ((x i / t) ^ p - (x i / t) ^ q) / (p - q) := by
  have hsub : p - q ≠ 0 := sub_ne_zero.mpr hpq
  have hpne : t ^ p ≠ 0 := (Real.rpow_pos_of_pos ht p).ne'
  have hqne : t ^ q ≠ 0 := (Real.rpow_pos_of_pos ht q).ne'
  rw [Real.rpow_sub ht, Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_sub_distrib]
  have hc :
      t ^ p * (p - q) * ((∑ i, ((x i / t) ^ p - (x i / t) ^ q)) / (p - q)) =
        t ^ p * ∑ i, ((x i / t) ^ p - (x i / t) ^ q) := by
    field_simp
  rw [hc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.div_rpow (hx i).le ht.le, Real.div_rpow (hx i).le ht.le]
  field_simp

/-- For $1 \le n$ and positive $t, x_1, \dots, x_n$, $t < G_{p,q}^{[n]}(x)$ holds if and only if
$0 < \sum_i \chi_{p,q}(x_i / t)$. -/
theorem lt_giniMean_iff_sum_giniChi_pos {n : ℕ} (hn : 1 ≤ n) {p q t : ℝ} {x : Fin n → ℝ}
    (ht : 0 < t) (hx : ∀ i, 0 < x i) :
    t < giniMean n p q x ↔ 0 < ∑ i, giniChi p q (x i / t) := by
  wlog hqp : q ≤ p generalizing p q
  · rw [giniMean_symm_params hn hx]
    simp_rw [giniChi_symm p q]
    exact this (le_of_not_ge hqp)
  rcases eq_or_lt_of_le hqp with rfl | hlt
  · rw [giniMean_eq_self]
    simp_rw [giniChi_self]
    have hsq : 0 < ∑ i, x i ^ q := sum_rpow_pos hn hx q
    have htq : 0 < t ^ q := Real.rpow_pos_of_pos ht q
    rw [← Real.log_lt_iff_lt_exp ht, lt_div_iff₀ hsq, ← sub_pos, sum_rpow_log_sub ht hx]
    exact ⟨fun h ↦ pos_of_mul_pos_right h htq.le, fun h ↦ mul_pos htq h⟩
  · rw [giniMean_of_ne hlt.ne']
    simp_rw [giniChi_of_ne hlt.ne']
    have hsp : 0 < ∑ i, x i ^ p := sum_rpow_pos hn hx p
    have hsq : 0 < ∑ i, x i ^ q := sum_rpow_pos hn hx q
    have hsub : 0 < p - q := sub_pos.mpr hlt
    have hdiv_pos : 0 < (∑ i, x i ^ p) / ∑ i, x i ^ q := div_pos hsp hsq
    have hrpow_iff :
        t < ((∑ i, x i ^ p) / ∑ i, x i ^ q) ^ (1 / (p - q)) ↔
          t ^ (p - q) < (∑ i, x i ^ p) / ∑ i, x i ^ q := by
      constructor
      · intro h
        have h1 := Real.rpow_lt_rpow ht.le h hsub
        rwa [← Real.rpow_mul hdiv_pos.le, one_div_mul_cancel hsub.ne', Real.rpow_one] at h1
      · intro h
        have h1 := Real.rpow_lt_rpow (Real.rpow_pos_of_pos ht _).le h (one_div_pos.mpr hsub)
        rwa [← Real.rpow_mul ht.le, mul_one_div_cancel hsub.ne', Real.rpow_one] at h1
    rw [hrpow_iff, lt_div_iff₀ hsq, ← sub_pos, sum_rpow_sub_rpow_mul hlt.ne' ht hx]
    have hfac : 0 < t ^ p * (p - q) := mul_pos (Real.rpow_pos_of_pos ht p) hsub
    exact ⟨fun h ↦ pos_of_mul_pos_right h hfac.le, fun h ↦ mul_pos hfac h⟩

/-- For $1 \le n$ and positive $t, x_1, \dots, x_n$, $G_{p,q}^{[n]}(x) < t$ holds if and only if
$\sum_i \chi_{p,q}(x_i / t) < 0$. -/
theorem giniMean_lt_iff_sum_giniChi_neg {n : ℕ} (hn : 1 ≤ n) {p q t : ℝ} {x : Fin n → ℝ}
    (ht : 0 < t) (hx : ∀ i, 0 < x i) :
    giniMean n p q x < t ↔ ∑ i, giniChi p q (x i / t) < 0 := by
  wlog hqp : q ≤ p generalizing p q
  · rw [giniMean_symm_params hn hx]
    simp_rw [giniChi_symm p q]
    exact this (le_of_not_ge hqp)
  rcases eq_or_lt_of_le hqp with rfl | hlt
  · rw [giniMean_eq_self]
    simp_rw [giniChi_self]
    have hsq : 0 < ∑ i, x i ^ q := sum_rpow_pos hn hx q
    have htq : 0 < t ^ q := Real.rpow_pos_of_pos ht q
    rw [← Real.lt_log_iff_exp_lt ht, div_lt_iff₀ hsq, ← sub_neg, sum_rpow_log_sub ht hx]
    exact ⟨fun h ↦ neg_of_mul_neg_right h htq.le, fun h ↦ mul_neg_of_pos_of_neg htq h⟩
  · rw [giniMean_of_ne hlt.ne']
    simp_rw [giniChi_of_ne hlt.ne']
    have hsp : 0 < ∑ i, x i ^ p := sum_rpow_pos hn hx p
    have hsq : 0 < ∑ i, x i ^ q := sum_rpow_pos hn hx q
    have hsub : 0 < p - q := sub_pos.mpr hlt
    have hdiv_pos : 0 < (∑ i, x i ^ p) / ∑ i, x i ^ q := div_pos hsp hsq
    have hrpow_iff :
        ((∑ i, x i ^ p) / ∑ i, x i ^ q) ^ (1 / (p - q)) < t ↔
          (∑ i, x i ^ p) / ∑ i, x i ^ q < t ^ (p - q) := by
      constructor
      · intro h
        have h1 := Real.rpow_lt_rpow (Real.rpow_pos_of_pos hdiv_pos _).le h hsub
        rwa [← Real.rpow_mul hdiv_pos.le, one_div_mul_cancel hsub.ne', Real.rpow_one] at h1
      · intro h
        have h1 := Real.rpow_lt_rpow hdiv_pos.le h (one_div_pos.mpr hsub)
        rwa [← Real.rpow_mul ht.le, mul_one_div_cancel hsub.ne', Real.rpow_one] at h1
    rw [hrpow_iff, div_lt_iff₀ hsq, ← sub_neg, sum_rpow_sub_rpow_mul hlt.ne' ht hx]
    have hfac : 0 < t ^ p * (p - q) := mul_pos (Real.rpow_pos_of_pos ht p) hsub
    exact ⟨fun h ↦ neg_of_mul_neg_right h hfac.le, fun h ↦ mul_neg_of_pos_of_neg hfac h⟩

/-- For $1 \le n$ and positive $t, x_1, \dots, x_n$, $t \le G_{p,q}^{[n]}(x)$ holds if and only if
$0 \le \sum_i \chi_{p,q}(x_i / t)$. -/
theorem le_giniMean_iff_sum_giniChi_nonneg {n : ℕ} (hn : 1 ≤ n) {p q t : ℝ} {x : Fin n → ℝ}
    (ht : 0 < t) (hx : ∀ i, 0 < x i) :
    t ≤ giniMean n p q x ↔ 0 ≤ ∑ i, giniChi p q (x i / t) := by
  rw [← not_lt, giniMean_lt_iff_sum_giniChi_neg hn ht hx, not_lt]

/-- For $1 \le n$ and positive $t, x_1, \dots, x_n$, $G_{p,q}^{[n]}(x) \le t$ holds if and only if
$\sum_i \chi_{p,q}(x_i / t) \le 0$. -/
theorem giniMean_le_iff_sum_giniChi_nonpos {n : ℕ} (hn : 1 ≤ n) {p q t : ℝ} {x : Fin n → ℝ}
    (ht : 0 < t) (hx : ∀ i, 0 < x i) :
    giniMean n p q x ≤ t ↔ ∑ i, giniChi p q (x i / t) ≤ 0 := by
  rw [← not_lt, lt_giniMean_iff_sum_giniChi_pos hn ht hx, not_lt]

/-- For $1 \le n$ and positive $t, x_1, \dots, x_n$, $t = G_{p,q}^{[n]}(x)$ holds if and only if
$0 = \sum_i \chi_{p,q}(x_i / t)$. -/
theorem eq_giniMean_iff_sum_giniChi_eq_zero {n : ℕ} (hn : 1 ≤ n) {p q t : ℝ} {x : Fin n → ℝ}
    (ht : 0 < t) (hx : ∀ i, 0 < x i) :
    t = giniMean n p q x ↔ 0 = ∑ i, giniChi p q (x i / t) := by
  rw [le_antisymm_iff, le_giniMean_iff_sum_giniChi_nonneg hn ht hx,
    giniMean_le_iff_sum_giniChi_nonpos hn ht hx, ← le_antisymm_iff]

/-- Simultaneous characterization of all five order relations ($<$, $\le$, $=$, $\ge$, $>$) between
$t > 0$ and $G_{p,q}^{[n]}(x)$ via $\sum_i \chi_{p,q}(x_i / t)$. -/
theorem rel_giniMean_iff_sum_giniChi {n : ℕ} (hn : 1 ≤ n) {p q t : ℝ} {x : Fin n → ℝ}
    (ht : 0 < t) (hx : ∀ i, 0 < x i) :
    (t < giniMean n p q x ↔ 0 < ∑ i, giniChi p q (x i / t)) ∧
      (t ≤ giniMean n p q x ↔ 0 ≤ ∑ i, giniChi p q (x i / t)) ∧
      (t = giniMean n p q x ↔ 0 = ∑ i, giniChi p q (x i / t)) ∧
      (giniMean n p q x ≤ t ↔ ∑ i, giniChi p q (x i / t) ≤ 0) ∧
      (giniMean n p q x < t ↔ ∑ i, giniChi p q (x i / t) < 0) :=
  ⟨lt_giniMean_iff_sum_giniChi_pos hn ht hx,
    le_giniMean_iff_sum_giniChi_nonneg hn ht hx,
    eq_giniMean_iff_sum_giniChi_eq_zero hn ht hx,
    giniMean_le_iff_sum_giniChi_nonpos hn ht hx,
    giniMean_lt_iff_sum_giniChi_neg hn ht hx⟩

/-! ### Fundamental properties of Gini means -/

/-- Positivity of the Gini mean $G_{p,q}^{[n]}(x) > 0$ for $1 \le n$ and positive inputs. -/
theorem giniMean_pos {n : ℕ} (hn : 1 ≤ n) {p q : ℝ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    0 < giniMean n p q x := by
  by_cases hpq : p = q
  · subst hpq
    rw [giniMean_eq_self]
    exact Real.exp_pos _
  · rw [giniMean_of_ne hpq]
    exact Real.rpow_pos_of_pos (div_pos (sum_rpow_pos hn hx p) (sum_rpow_pos hn hx q)) _

/-- Lower mean bound $\min_i x_i \le G_{p,q}^{[n]}(x)$ for $1 \le n$ and positive inputs. -/
theorem sInf_range_le_giniMean {n : ℕ} (hn : 1 ≤ n) {p q : ℝ} {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) :
    sInf (Set.range x) ≤ giniMean n p q x := by
  have hne : (Set.range x).Nonempty := @Set.range_nonempty _ _ (fin_nonempty_of_one_le hn) x
  have hfin : (Set.range x).Finite := Set.finite_range x
  obtain ⟨i₀, hi₀⟩ := hne.csInf_mem hfin
  have hmin_pos : 0 < sInf (Set.range x) := hi₀ ▸ hx i₀
  rw [le_giniMean_iff_sum_giniChi_nonneg hn hmin_pos hx]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hle : sInf (Set.range x) ≤ x i := csInf_le hfin.bddBelow ⟨i, rfl⟩
  exact (giniChi_nonneg_iff (div_pos (hx i) hmin_pos)).mpr ((one_le_div hmin_pos).mpr hle)

/-- Upper mean bound $G_{p,q}^{[n]}(x) \le \max_i x_i$ for $1 \le n$ and positive inputs. -/
theorem giniMean_le_sSup_range {n : ℕ} (hn : 1 ≤ n) {p q : ℝ} {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) :
    giniMean n p q x ≤ sSup (Set.range x) := by
  have hne : (Set.range x).Nonempty := @Set.range_nonempty _ _ (fin_nonempty_of_one_le hn) x
  have hfin : (Set.range x).Finite := Set.finite_range x
  obtain ⟨i₁, hi₁⟩ := hne.csSup_mem hfin
  have hmax_pos : 0 < sSup (Set.range x) := hi₁ ▸ hx i₁
  rw [giniMean_le_iff_sum_giniChi_nonpos hn hmax_pos hx]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  have hle : x i ≤ sSup (Set.range x) := le_csSup hfin.bddAbove ⟨i, rfl⟩
  exact (giniChi_nonpos_iff (div_pos (hx i) hmax_pos)).mpr ((div_le_one hmax_pos).mpr hle)

/-- Strict mean property: when $\min_i x_i < \max_i x_i$, the Gini mean lies strictly between the
minimum and maximum of $x_1, \dots, x_n$. -/
theorem sInf_range_lt_giniMean_and_lt_sSup_range {n : ℕ} (hn : 1 ≤ n) {p q : ℝ}
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (hstrict : sInf (Set.range x) < sSup (Set.range x)) :
    sInf (Set.range x) < giniMean n p q x ∧ giniMean n p q x < sSup (Set.range x) := by
  have hne : (Set.range x).Nonempty := @Set.range_nonempty _ _ (fin_nonempty_of_one_le hn) x
  have hfin : (Set.range x).Finite := Set.finite_range x
  obtain ⟨i₀, hi₀⟩ := hne.csInf_mem hfin
  obtain ⟨i₁, hi₁⟩ := hne.csSup_mem hfin
  have hmin_pos : 0 < sInf (Set.range x) := hi₀ ▸ hx i₀
  have hmax_pos : 0 < sSup (Set.range x) := hi₁ ▸ hx i₁
  constructor
  · rw [lt_giniMean_iff_sum_giniChi_pos hn hmin_pos hx]
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₁, Finset.mem_univ i₁, ?_⟩
    · have hle : sInf (Set.range x) ≤ x i := csInf_le hfin.bddBelow ⟨i, rfl⟩
      exact (giniChi_nonneg_iff (div_pos (hx i) hmin_pos)).mpr ((one_le_div hmin_pos).mpr hle)
    · have hlt : sInf (Set.range x) < x i₁ := hi₁.symm ▸ hstrict
      exact (giniChi_pos_iff (div_pos (hx i₁) hmin_pos)).mpr ((one_lt_div hmin_pos).mpr hlt)
  · rw [giniMean_lt_iff_sum_giniChi_neg hn hmax_pos hx]
    refine Finset.sum_neg' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · have hle : x i ≤ sSup (Set.range x) := le_csSup hfin.bddAbove ⟨i, rfl⟩
      exact (giniChi_nonpos_iff (div_pos (hx i) hmax_pos)).mpr ((div_le_one hmax_pos).mpr hle)
    · have hlt : x i₀ < sSup (Set.range x) := hi₀.symm ▸ hstrict
      exact (giniChi_neg_iff (div_pos (hx i₀) hmax_pos)).mpr ((div_lt_one hmax_pos).mpr hlt)

/-- Positive homogeneity of Gini means: $G_{p,q}^{[n]}(t x) = t G_{p,q}^{[n]}(x)$ for $t > 0$ and
positive inputs. -/
theorem giniMean_homog {n : ℕ} (hn : 1 ≤ n) {p q t : ℝ} {x : Fin n → ℝ}
    (ht : 0 < t) (hx : ∀ i, 0 < x i) :
    giniMean n p q (fun i ↦ t * x i) = t * giniMean n p q x := by
  symm
  have hm : 0 < giniMean n p q x := giniMean_pos hn hx
  have htm : 0 < t * giniMean n p q x := mul_pos ht hm
  have htx : ∀ i, 0 < t * x i := fun i ↦ mul_pos ht (hx i)
  rw [eq_giniMean_iff_sum_giniChi_eq_zero hn htm htx]
  have hcancel : ∀ i, (t * x i) / (t * giniMean n p q x) = x i / giniMean n p q x :=
    fun i ↦ mul_div_mul_left (x i) (giniMean n p q x) ht.ne'
  simp_rw [hcancel]
  exact (eq_giniMean_iff_sum_giniChi_eq_zero hn hm hx).mp rfl

/-- Smoothness ($C^\infty$) of $G_{p,q}^{[n]}$ on the positive orthant $(0, \infty)^n$. -/
theorem contDiffOn_giniMean {n : ℕ} (hn : 1 ≤ n) (p q : ℝ) :
    ContDiffOn ℝ ∞ (giniMean n p q) {x : Fin n → ℝ | ∀ i, 0 < x i} := by
  let U : Set (Fin n → ℝ) := {x : Fin n → ℝ | ∀ i, 0 < x i}
  have hcoord : ∀ i : Fin n, ContDiffOn ℝ ∞ (fun x : Fin n → ℝ ↦ x i) U :=
    fun i ↦ (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i).contDiffOn
  have hrpow : ∀ (r : ℝ) (i : Fin n), ContDiffOn ℝ ∞ (fun x : Fin n → ℝ ↦ x i ^ r) U :=
    fun r i ↦ (hcoord i).rpow_const_of_ne fun x hx ↦ (hx i).ne'
  have hsum_rpow : ∀ r : ℝ, ContDiffOn ℝ ∞ (fun x : Fin n → ℝ ↦ ∑ i, x i ^ r) U :=
    fun r ↦ ContDiffOn.sum fun i _ ↦ hrpow r i
  by_cases hpq : p = q
  · subst hpq
    have hnum : ContDiffOn ℝ ∞ (fun x : Fin n → ℝ ↦ ∑ i, x i ^ p * Real.log (x i)) U :=
      ContDiffOn.sum fun i _ ↦ (hrpow p i).mul ((hcoord i).log fun x hx ↦ (hx i).ne')
    have hquot : ContDiffOn ℝ ∞
        (fun x : Fin n → ℝ ↦ (∑ i, x i ^ p * Real.log (x i)) / ∑ i, x i ^ p) U :=
      hnum.div (hsum_rpow p) fun x hx ↦ (sum_rpow_pos hn hx p).ne'
    exact hquot.exp.congr fun x _ ↦ giniMean_eq_self n p x
  · have hquot : ContDiffOn ℝ ∞
        (fun x : Fin n → ℝ ↦ (∑ i, x i ^ p) / ∑ i, x i ^ q) U :=
      (hsum_rpow p).div (hsum_rpow q) fun x hx ↦ (sum_rpow_pos hn hx q).ne'
    have hpow : ContDiffOn ℝ ∞
        (fun x : Fin n → ℝ ↦ ((∑ i, x i ^ p) / ∑ i, x i ^ q) ^ (1 / (p - q))) U :=
      hquot.rpow_const_of_ne
        fun x hx ↦ (div_pos (sum_rpow_pos hn hx p) (sum_rpow_pos hn hx q)).ne'
    exact hpow.congr fun x _ ↦ giniMean_of_ne hpq x

/-- Continuity of $G_{p,q}^{[n]}$ on the positive orthant $(0, \infty)^n$. -/
theorem continuousOn_giniMean {n : ℕ} (hn : 1 ≤ n) (p q : ℝ) :
    ContinuousOn (giniMean n p q) {x : Fin n → ℝ | ∀ i, 0 < x i} :=
  (contDiffOn_giniMean hn p q).continuousOn

/-- Permutation invariance of $G_{p,q}^{[n]}$ under any permutation of its $n$ variables. -/
theorem giniMean_comp_perm (n : ℕ) (p q : ℝ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    giniMean n p q (x ∘ σ) = giniMean n p q x := by
  by_cases hpq : p = q
  · subst hpq
    simp only [giniMean_eq_self, Function.comp_apply]
    rw [Equiv.sum_comp σ (fun i ↦ x i ^ p * Real.log (x i)),
      Equiv.sum_comp σ (fun i ↦ x i ^ p)]
  · simp only [giniMean_of_ne hpq, Function.comp_apply]
    rw [Equiv.sum_comp σ (fun i ↦ x i ^ p), Equiv.sum_comp σ (fun i ↦ x i ^ q)]

/-- Power-rescaling identity $G_{t p, t q}^{[n]}(x) = (G_{p,q}^{[n]}(x_1^t, \dots, x_n^t))^{1/t}$
for $t \ne 0$, $1 \le n$, and positive inputs. -/
theorem giniMean_mul_params {n : ℕ} (hn : 1 ≤ n) {p q t : ℝ} {x : Fin n → ℝ}
    (ht : t ≠ 0) (hx : ∀ i, 0 < x i) :
    giniMean n (t * p) (t * q) x = (giniMean n p q (fun i ↦ x i ^ t)) ^ (1 / t) := by
  by_cases hpq : p = q
  · subst hpq
    rw [giniMean_eq_self, giniMean_eq_self]
    have hnum : (∑ i, (x i ^ t) ^ p * Real.log (x i ^ t)) =
        t * ∑ i, x i ^ (t * p) * Real.log (x i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Real.rpow_mul (hx i).le, Real.log_rpow (hx i)]
      ring
    have hden : (∑ i, (x i ^ t) ^ p) = ∑ i, x i ^ (t * p) :=
      Finset.sum_congr rfl fun i _ ↦ (Real.rpow_mul (hx i).le t p).symm
    rw [hnum, hden, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1
    field_simp
  · have htpq : t * p ≠ t * q := fun h ↦ hpq (mul_left_cancel₀ ht h)
    rw [giniMean_of_ne htpq, giniMean_of_ne hpq]
    have hp_eq : (∑ i, (x i ^ t) ^ p) = ∑ i, x i ^ (t * p) :=
      Finset.sum_congr rfl fun i _ ↦ (Real.rpow_mul (hx i).le t p).symm
    have hq_eq : (∑ i, (x i ^ t) ^ q) = ∑ i, x i ^ (t * q) :=
      Finset.sum_congr rfl fun i _ ↦ (Real.rpow_mul (hx i).le t q).symm
    rw [hp_eq, hq_eq]
    have hdiv_pos : 0 < (∑ i, x i ^ (t * p)) / ∑ i, x i ^ (t * q) :=
      div_pos (sum_rpow_pos hn hx (t * p)) (sum_rpow_pos hn hx (t * q))
    rw [← Real.rpow_mul hdiv_pos.le]
    congr 1
    have hsub : p - q ≠ 0 := sub_ne_zero.mpr hpq
    have htsub : t * p - t * q ≠ 0 := sub_ne_zero.mpr htpq
    field_simp

/-! ### Integral representations, parameter monotonicity, and parameter continuity -/

/-- Integral representation $\chi_{p,q}(t) = \ln t \int_0^1 t^{(1 - \theta) q + \theta p}\,d\theta$
valid for all $(p, q) \in \mathbb{R}^2$ and $t > 0$. -/
theorem giniChi_eq_log_mul_integral {p q t : ℝ} (ht : 0 < t) :
    giniChi p q t = Real.log t * ∫ θ in (0 : ℝ)..1, t ^ ((1 - θ) * q + θ * p) := by
  by_cases hpq : p = q
  · subst hpq
    have hlin : ∀ θ : ℝ, (1 - θ) * p + θ * p = p := fun θ ↦ by ring
    simp_rw [hlin]
    rw [giniChi_self, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul, mul_comm]
  · rw [giniChi_of_ne hpq, ← intervalIntegral.integral_const_mul]
    have hsub : p - q ≠ 0 := sub_ne_zero.mpr hpq
    let F : ℝ → ℝ := fun θ ↦ t ^ ((1 - θ) * q + θ * p) / (p - q)
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (Real.log t * t ^ ((1 - θ) * q + θ * p)) θ := by
      intro θ _
      have hlin : HasDerivAt (fun u : ℝ ↦ (1 - u) * q + u * p) (p - q) θ := by
        have h1 : HasDerivAt (fun u : ℝ ↦ (1 - u) * q) (-q) θ := by
          simpa using ((hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_id θ)).mul_const q
        have h2 : HasDerivAt (fun u : ℝ ↦ u * p) p θ := by
          simpa using (hasDerivAt_id θ).mul_const p
        convert h1.add h2 using 1
        ring
      have hrpow : HasDerivAt (fun u : ℝ ↦ t ^ ((1 - u) * q + u * p))
          (Real.log t * (p - q) * t ^ ((1 - θ) * q + θ * p)) θ :=
        hlin.const_rpow ht
      convert hrpow.div_const (p - q) using 1
      field_simp
    have hg_cont : Continuous fun θ : ℝ ↦ (1 - θ) * q + θ * p :=
      ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)
    have hcont : Continuous fun θ : ℝ ↦ Real.log t * t ^ ((1 - θ) * q + θ * p) :=
      continuous_const.mul (continuous_const.rpow hg_cont fun _ ↦ Or.inl ht.ne')
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    simp only [F, sub_self, zero_mul, one_mul, zero_add, sub_zero, add_zero]
    ring

private theorem log_mul_rpow_mono {t a b : ℝ} (ht : 0 < t) (hab : a ≤ b) :
    Real.log t * t ^ a ≤ Real.log t * t ^ b := by
  by_cases ht1 : 1 ≤ t
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1 hab)
      (Real.log_nonneg ht1)
  · push Not at ht1
    exact mul_le_mul_of_nonpos_left (Real.rpow_le_rpow_of_exponent_ge ht ht1.le hab)
      (Real.log_nonpos ht.le ht1.le)

/-- Coordinatewise monotonicity of $\chi_{p,q}(t)$ in $(p, q)$: if $r \le p$, $s \le q$, and
$t > 0$, then $\chi_{r,s}(t) \le \chi_{p,q}(t)$. -/
theorem giniChi_mono_params {r s p q t : ℝ} (hrp : r ≤ p) (hsq : s ≤ q) (ht : 0 < t) :
    giniChi r s t ≤ giniChi p q t := by
  rw [giniChi_eq_log_mul_integral ht, giniChi_eq_log_mul_integral ht,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  have hint : ∀ u v : ℝ,
      IntervalIntegrable (fun θ : ℝ ↦ Real.log t * t ^ ((1 - θ) * v + θ * u))
        MeasureTheory.volume 0 1 := by
    intro u v
    have hlin : Continuous fun θ : ℝ ↦ (1 - θ) * v + θ * u :=
      ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)
    exact (continuous_const.mul
      (continuous_const.rpow hlin fun _ ↦ Or.inl ht.ne')).intervalIntegrable 0 1
  refine intervalIntegral.integral_mono_on zero_le_one (hint r s) (hint p q) fun θ hθ ↦ ?_
  have hθ0 : 0 ≤ θ := hθ.1
  have hθ1 : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2
  have hexp : (1 - θ) * s + θ * r ≤ (1 - θ) * q + θ * p :=
    add_le_add (mul_le_mul_of_nonneg_left hsq hθ1) (mul_le_mul_of_nonneg_left hrp hθ0)
  exact log_mul_rpow_mono ht hexp

/-- Coordinatewise monotonicity of $G_{p,q}^{[n]}(x)$ in $(p, q)$: if $r \le p$, $s \le q$,
$1 \le n$, and $x_1, \dots, x_n > 0$, then $G_{r,s}^{[n]}(x) \le G_{p,q}^{[n]}(x)$. -/
theorem giniMean_mono_params {n : ℕ} (hn : 1 ≤ n) {r s p q : ℝ} {x : Fin n → ℝ}
    (hrp : r ≤ p) (hsq : s ≤ q) (hx : ∀ i, 0 < x i) :
    giniMean n r s x ≤ giniMean n p q x := by
  have hm : 0 < giniMean n r s x := giniMean_pos hn hx
  rw [le_giniMean_iff_sum_giniChi_nonneg hn hm hx]
  have hzero : 0 = ∑ i, giniChi r s (x i / giniMean n r s x) :=
    (eq_giniMean_iff_sum_giniChi_eq_zero hn hm hx).mp rfl
  rw [hzero]
  exact Finset.sum_le_sum fun i _ ↦ giniChi_mono_params hrp hsq (div_pos (hx i) hm)

private theorem giniMean_eq_exp_integral {n : ℕ} (hn : 1 ≤ n) (p q : ℝ) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) :
    giniMean n p q x =
      Real.exp (∫ θ in (0 : ℝ)..1,
        (∑ i, x i ^ ((1 - θ) * q + θ * p) * Real.log (x i)) /
          ∑ i, x i ^ ((1 - θ) * q + θ * p)) := by
  by_cases hpq : p = q
  · subst hpq
    have hlin : ∀ θ : ℝ, (1 - θ) * p + θ * p = p := fun θ ↦ by ring
    simp_rw [hlin]
    rw [giniMean_eq_self, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  · rw [giniMean_of_ne hpq]
    have hsub : p - q ≠ 0 := sub_ne_zero.mpr hpq
    let g : ℝ → ℝ := fun θ ↦ (1 - θ) * q + θ * p
    let S : ℝ → ℝ := fun θ ↦ ∑ i, x i ^ g θ
    let F : ℝ → ℝ := fun θ ↦ Real.log (S θ) / (p - q)
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F ((∑ i, x i ^ g θ * Real.log (x i)) / S θ) θ := by
      intro θ _
      have hg : HasDerivAt g (p - q) θ := by
        have h1 : HasDerivAt (fun u : ℝ ↦ (1 - u) * q) (-q) θ := by
          simpa using ((hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_id θ)).mul_const q
        have h2 : HasDerivAt (fun u : ℝ ↦ u * p) p θ := by
          simpa using (hasDerivAt_id θ).mul_const p
        convert h1.add h2 using 1
        ring
      have hS : HasDerivAt S (∑ i, Real.log (x i) * (p - q) * x i ^ g θ) θ :=
        HasDerivAt.fun_sum fun i _ ↦ hg.const_rpow (hx i)
      have hS_pos : 0 < S θ := sum_rpow_pos hn hx (g θ)
      have hlog : HasDerivAt (fun u ↦ Real.log (S u))
          ((∑ i, Real.log (x i) * (p - q) * x i ^ g θ) / S θ) θ :=
        hS.log hS_pos.ne'
      convert hlog.div_const (p - q) using 1
      have hsum_eq : (∑ i, Real.log (x i) * (p - q) * x i ^ g θ) =
          (p - q) * ∑ i, x i ^ g θ * Real.log (x i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum_eq]
      have hSne : S θ ≠ 0 := hS_pos.ne'
      field_simp
    have hg_cont : Continuous g :=
      ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)
    have hcont : Continuous fun θ : ℝ ↦ (∑ i, x i ^ g θ * Real.log (x i)) / S θ := by
      have hnum : Continuous fun θ : ℝ ↦ ∑ i, x i ^ g θ * Real.log (x i) :=
        continuous_finsetSum _ fun i _ ↦
          (continuous_const.rpow hg_cont fun _ ↦ Or.inl (hx i).ne').mul continuous_const
      have hden : Continuous S :=
        continuous_finsetSum _ fun i _ ↦ continuous_const.rpow hg_cont fun _ ↦ Or.inl (hx i).ne'
      exact hnum.div hden fun θ ↦ (sum_rpow_pos hn hx (g θ)).ne'
    change ((∑ i, x i ^ p) / ∑ i, x i ^ q) ^ (1 / (p - q)) =
      Real.exp (∫ θ in (0 : ℝ)..1, (∑ i, x i ^ g θ * Real.log (x i)) / S θ)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    have hF1 : F 1 = Real.log (∑ i, x i ^ p) / (p - q) := by
      simp [F, S, g]
    have hF0 : F 0 = Real.log (∑ i, x i ^ q) / (p - q) := by
      simp [F, S, g]
    rw [hF1, hF0, ← sub_div, ← Real.log_div (sum_rpow_pos hn hx p).ne' (sum_rpow_pos hn hx q).ne']
    rw [Real.rpow_def_of_pos (div_pos (sum_rpow_pos hn hx p) (sum_rpow_pos hn hx q))]
    congr 1
    ring

/-- Joint continuity of $(p, q) \mapsto G_{p,q}^{[n]}(x)$ on $\mathbb{R}^2$ for fixed $1 \le n$
and positive tuple $x$. -/
theorem continuous_giniMean_params {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    Continuous (fun pq : ℝ × ℝ ↦ giniMean n pq.1 pq.2 x) := by
  have heq : (fun pq : ℝ × ℝ ↦ giniMean n pq.1 pq.2 x) =
      fun pq : ℝ × ℝ ↦ Real.exp (∫ θ in (0 : ℝ)..1,
        (∑ i, x i ^ ((1 - θ) * pq.2 + θ * pq.1) * Real.log (x i)) /
          ∑ i, x i ^ ((1 - θ) * pq.2 + θ * pq.1)) :=
    funext fun pq ↦ giniMean_eq_exp_integral hn pq.1 pq.2 hx
  rw [heq]
  let f : (ℝ × ℝ) → ℝ → ℝ := fun pq θ ↦
    (∑ i, x i ^ ((1 - θ) * pq.2 + θ * pq.1) * Real.log (x i)) /
      ∑ i, x i ^ ((1 - θ) * pq.2 + θ * pq.1)
  have hexp_cont : Continuous fun z : (ℝ × ℝ) × ℝ ↦ (1 - z.2) * z.1.2 + z.2 * z.1.1 :=
    ((continuous_const.sub continuous_snd).mul (continuous_snd.comp continuous_fst)).add
      (continuous_snd.mul (continuous_fst.comp continuous_fst))
  have hf_cont : Continuous f.uncurry := by
    have hnum : Continuous fun z : (ℝ × ℝ) × ℝ ↦
        ∑ i, x i ^ ((1 - z.2) * z.1.2 + z.2 * z.1.1) * Real.log (x i) :=
      continuous_finsetSum _ fun i _ ↦
        (continuous_const.rpow hexp_cont fun _ ↦ Or.inl (hx i).ne').mul continuous_const
    have hden : Continuous fun z : (ℝ × ℝ) × ℝ ↦
        ∑ i, x i ^ ((1 - z.2) * z.1.2 + z.2 * z.1.1) :=
      continuous_finsetSum _ fun i _ ↦ continuous_const.rpow hexp_cont fun _ ↦ Or.inl (hx i).ne'
    exact hnum.div hden fun z ↦ (sum_rpow_pos hn hx _).ne'
  exact Real.continuous_exp.comp
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf_cont 0 1)

/-! ### Positive-subinterval closure and infimum identities -/

/-- Every subset $I \subseteq (0, \infty)$ is bounded below (by $0$). -/
theorem bddBelow_of_subset_Ioi_zero {I : Set ℝ} (hI : I ⊆ Set.Ioi 0) : BddBelow I :=
  ⟨0, fun _ hx ↦ (hI hx).le⟩

/-- Scaling a subset $I \subseteq (0, \infty)$ by $t > 0$ remains inside $(0, \infty)$. -/
theorem smul_subset_Ioi_zero {I : Set ℝ} {t : ℝ} (hI : I ⊆ Set.Ioi 0) (ht : 0 < t) :
    t • I ⊆ Set.Ioi 0 := by
  rintro _ ⟨x, hx, rfl⟩
  exact mul_pos ht (hI hx)

/-- Scaling an order-connected set $I \subseteq \mathbb{R}$ by $t > 0$ preserves
order-connectedness. -/
theorem ordConnected_smul {I : Set ℝ} {t : ℝ} (hI : I.OrdConnected) (ht : 0 < t) :
    (t • I).OrdConnected := by
  refine ⟨fun u hu v hv z hz ↦ ?_⟩
  rcases hu with ⟨x, hx, rfl⟩
  rcases hv with ⟨y, hy, rfl⟩
  refine ⟨z / t, hI.out hx hy ⟨(le_div_iff₀' ht).mpr hz.1, (div_le_iff₀' ht).mpr hz.2⟩, ?_⟩
  exact mul_div_cancel₀ z ht.ne'

/-- Pointwise inversion maps any subset $I \subseteq (0, \infty)$ into $(0, \infty)$. -/
theorem inv_subset_Ioi_zero {I : Set ℝ} (hI : I ⊆ Set.Ioi 0) : I⁻¹ ⊆ Set.Ioi 0 :=
  fun _ hx ↦ inv_pos.mp (hI hx)

/-- Pointwise inversion preserves order-connectedness on subsets $I \subseteq (0, \infty)$. -/
theorem ordConnected_inv {I : Set ℝ} (hI_pos : I ⊆ Set.Ioi 0) (hI : I.OrdConnected) :
    I⁻¹.OrdConnected := by
  refine ⟨fun u hu v hv z hz ↦ ?_⟩
  have hu_pos : 0 < u := inv_subset_Ioi_zero hI_pos hu
  have hv_pos : 0 < v := inv_subset_Ioi_zero hI_pos hv
  have hz_pos : 0 < z := lt_of_lt_of_le hu_pos hz.1
  exact hI.out hv hu ⟨(inv_le_inv₀ hv_pos hz_pos).mpr hz.2, (inv_le_inv₀ hz_pos hu_pos).mpr hz.1⟩

/-- Raising any subset $I \subseteq (0, \infty)$ to a real power $\tau$ remains inside
$(0, \infty)$. -/
theorem intervalRpow_subset_Ioi_zero {I : Set ℝ} (hI : I ⊆ Set.Ioi 0) (τ : ℝ) :
    intervalRpow I τ ⊆ Set.Ioi 0 := by
  rintro _ ⟨x, hx, rfl⟩
  exact Real.rpow_pos_of_pos (hI hx) τ

/-- Raising an order-connected subset $I \subseteq (0, \infty)$ to a nonzero real power $\tau$
preserves order-connectedness. -/
theorem ordConnected_intervalRpow {I : Set ℝ} {τ : ℝ} (hI_pos : I ⊆ Set.Ioi 0)
    (hI : I.OrdConnected) (hτ : τ ≠ 0) :
    (intervalRpow I τ).OrdConnected := by
  refine ⟨fun u hu v hv z hz ↦ ?_⟩
  rcases hu with ⟨x, hx, rfl⟩
  rcases hv with ⟨y, hy, rfl⟩
  have hx_pos : 0 < x := hI_pos hx
  have hy_pos : 0 < y := hI_pos hy
  have hu_pos : 0 < x ^ τ := Real.rpow_pos_of_pos hx_pos τ
  have hv_pos : 0 < y ^ τ := Real.rpow_pos_of_pos hy_pos τ
  have hz_pos : 0 < z := lt_of_lt_of_le hu_pos hz.1
  have hx_inv : (x ^ τ) ^ (1 / τ) = x := by
    rw [← Real.rpow_mul hx_pos.le, mul_one_div_cancel hτ, Real.rpow_one]
  have hy_inv : (y ^ τ) ^ (1 / τ) = y := by
    rw [← Real.rpow_mul hy_pos.le, mul_one_div_cancel hτ, Real.rpow_one]
  refine ⟨z ^ (1 / τ), ?_, ?_⟩
  · rcases lt_or_gt_of_ne hτ with hneg | hpos
    · have hexp : 1 / τ ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one hneg.le
      have h1 : y ≤ z ^ (1 / τ) := hy_inv ▸ Real.rpow_le_rpow_of_nonpos hz_pos hz.2 hexp
      have h2 : z ^ (1 / τ) ≤ x := hx_inv ▸ Real.rpow_le_rpow_of_nonpos hu_pos hz.1 hexp
      exact hI.out hy hx ⟨h1, h2⟩
    · have hexp : 0 ≤ 1 / τ := one_div_nonneg.mpr hpos.le
      have h1 : x ≤ z ^ (1 / τ) := hx_inv ▸ Real.rpow_le_rpow hu_pos.le hz.1 hexp
      have h2 : z ^ (1 / τ) ≤ y := hy_inv ▸ Real.rpow_le_rpow hz_pos.le hz.2 hexp
      exact hI.out hx hy ⟨h1, h2⟩
  · dsimp only
    rw [← Real.rpow_mul hz_pos.le, one_div_mul_cancel hτ, Real.rpow_one]

/-- Pointwise multiplication of two subsets $I, J \subseteq (0, \infty)$ remains inside
$(0, \infty)$. -/
theorem mul_subset_Ioi_zero {I J : Set ℝ} (hI : I ⊆ Set.Ioi 0) (hJ : J ⊆ Set.Ioi 0) :
    I * J ⊆ Set.Ioi 0 := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact mul_pos (hI hx) (hJ hy)

/-- Pointwise multiplication of two order-connected subsets $I, J \subseteq (0, \infty)$ is
order-connected. -/
theorem ordConnected_mul {I J : Set ℝ} (hI_pos : I ⊆ Set.Ioi 0) (hI : I.OrdConnected)
    (hJ_pos : J ⊆ Set.Ioi 0) (hJ : J.OrdConnected) :
    (I * J).OrdConnected := by
  refine ⟨fun u hu v hv z hz ↦ ?_⟩
  rcases hu with ⟨x₁, hx₁, y₁, hy₁, rfl⟩
  rcases hv with ⟨x₂, hx₂, y₂, hy₂, rfl⟩
  have hx₁_pos : 0 < x₁ := hI_pos hx₁
  have hy₂_pos : 0 < y₂ := hJ_pos hy₂
  rcases le_total z (x₁ * y₂) with hz_le | hz_ge
  · have hy_mem : z / x₁ ∈ J :=
      hJ.out hy₁ hy₂ ⟨(le_div_iff₀' hx₁_pos).mpr hz.1, (div_le_iff₀' hx₁_pos).mpr hz_le⟩
    exact ⟨x₁, hx₁, z / x₁, hy_mem, mul_div_cancel₀ z hx₁_pos.ne'⟩
  · have hx_mem : z / y₂ ∈ I :=
      hI.out hx₁ hx₂ ⟨(le_div_iff₀ hy₂_pos).mpr hz_ge, (div_le_iff₀ hy₂_pos).mpr hz.2⟩
    exact ⟨z / y₂, hx_mem, y₂, hy₂, div_mul_cancel₀ z hy₂_pos.ne'⟩

/-- Positive homogeneity of the infimum: $\inf(t \cdot I) = t \inf I$ for nonempty
$I \subseteq (0, \infty)$ and $t > 0$. -/
theorem sInf_smul_pos {I : Set ℝ} {t : ℝ} (hI_pos : I ⊆ Set.Ioi 0) (hI_ne : I.Nonempty)
    (ht : 0 < t) :
    sInf (t • I) = t * sInf I := by
  have hbddI : BddBelow I := bddBelow_of_subset_Ioi_zero hI_pos
  have hbdd_smul : BddBelow (t • I) :=
    bddBelow_of_subset_Ioi_zero (smul_subset_Ioi_zero hI_pos ht)
  refine le_antisymm ?_ ?_
  · rw [← div_le_iff₀' ht]
    refine le_csInf hI_ne fun x hx ↦ ?_
    rw [div_le_iff₀' ht]
    exact csInf_le hbdd_smul ⟨x, hx, rfl⟩
  · refine le_csInf hI_ne.smul_set ?_
    rintro _ ⟨x, hx, rfl⟩
    exact mul_le_mul_of_nonneg_left (csInf_le hbddI hx) ht.le

/-- Power identity for the infimum: $\inf(I^t) = (\inf I)^t$ for nonempty $I \subseteq (0, \infty)$
and $t > 0$. -/
theorem sInf_intervalRpow_pos {I : Set ℝ} {t : ℝ} (hI_pos : I ⊆ Set.Ioi 0) (hI_ne : I.Nonempty)
    (ht : 0 < t) :
    sInf (intervalRpow I t) = (sInf I) ^ t := by
  have hbddI : BddBelow I := bddBelow_of_subset_Ioi_zero hI_pos
  have hsInf_nonneg : 0 ≤ sInf I := le_csInf hI_ne fun x hx ↦ (hI_pos hx).le
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt (hI_ne.image _) ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact Real.rpow_le_rpow hsInf_nonneg (csInf_le hbddI hx) ht.le
  · intro w hw
    have hw_pos : 0 < w := lt_of_le_of_lt (Real.rpow_nonneg hsInf_nonneg t) hw
    have hlt : sInf I < w ^ (1 / t) := by
      by_contra hge
      push Not at hge
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hw_pos.le _) hge ht.le
      rw [← Real.rpow_mul hw_pos.le, one_div_mul_cancel ht.ne', Real.rpow_one] at hpow
      exact not_lt_of_ge hpow hw
    obtain ⟨x, hx, hx_lt⟩ := exists_lt_of_csInf_lt hI_ne hlt
    refine ⟨x ^ t, ⟨x, hx, rfl⟩, ?_⟩
    have hpow := Real.rpow_lt_rpow (hI_pos hx).le hx_lt ht
    rwa [← Real.rpow_mul hw_pos.le, one_div_mul_cancel ht.ne', Real.rpow_one] at hpow

/-- Multiplicativity of the infimum: $\inf(I \cdot J) = \inf I \cdot \inf J$ for nonempty subsets
$I, J \subseteq (0, \infty)$. -/
theorem sInf_mul_pos {I J : Set ℝ} (hI_pos : I ⊆ Set.Ioi 0) (hI_ne : I.Nonempty)
    (hJ_pos : J ⊆ Set.Ioi 0) (hJ_ne : J.Nonempty) :
    sInf (I * J) = sInf I * sInf J := by
  have hbddI : BddBelow I := bddBelow_of_subset_Ioi_zero hI_pos
  have hbddJ : BddBelow J := bddBelow_of_subset_Ioi_zero hJ_pos
  have hbddIJ : BddBelow (I * J) :=
    bddBelow_of_subset_Ioi_zero (mul_subset_Ioi_zero hI_pos hJ_pos)
  have hsInfI_nonneg : 0 ≤ sInf I := le_csInf hI_ne fun x hx ↦ (hI_pos hx).le
  have hsInfJ_nonneg : 0 ≤ sInf J := le_csInf hJ_ne fun y hy ↦ (hJ_pos hy).le
  refine le_antisymm ?_ ?_
  · have hbound : ∀ x ∈ I, sInf (I * J) ≤ x * sInf J := by
      intro x hx
      have hsub : x • J ⊆ I * J := by
        rintro _ ⟨y, hy, rfl⟩
        exact ⟨x, hx, y, hy, rfl⟩
      exact (csInf_le_csInf hbddIJ hJ_ne.smul_set hsub).trans_eq
        (sInf_smul_pos hJ_pos hJ_ne (hI_pos hx))
    rcases eq_or_lt_of_le hsInfJ_nonneg with hJ0 | hJ_pos_inf
    · obtain ⟨x₀, hx₀⟩ := hI_ne
      have hle0 : sInf (I * J) ≤ 0 := by simpa [← hJ0] using hbound x₀ hx₀
      simpa [← hJ0] using hle0
    · rw [← div_le_iff₀ hJ_pos_inf]
      exact le_csInf hI_ne fun x hx ↦ (div_le_iff₀ hJ_pos_inf).mpr (hbound x hx)
  · refine le_csInf (hI_ne.mul hJ_ne) ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact mul_le_mul (csInf_le hbddI hx) (csInf_le hbddJ hy) hsInfJ_nonneg (hI_pos hx).le

/-- Infimum of the pointwise inverse of a nonempty bounded-above subset $I \subseteq (0, \infty)$:
$\inf(I^{-1}) = (\sup I)^{-1}$. -/
theorem sInf_inv_of_bddAbove {I : Set ℝ} (hI_pos : I ⊆ Set.Ioi 0) (hI_ne : I.Nonempty)
    (hI_bdd : BddAbove I) :
    sInf I⁻¹ = (sSup I)⁻¹ := by
  obtain ⟨x₀, hx₀⟩ := hI_ne
  have hsSup_pos : 0 < sSup I := lt_of_lt_of_le (hI_pos hx₀) (le_csSup hI_bdd hx₀)
  have hinv_ne : I⁻¹.Nonempty := ⟨x₀⁻¹, by simpa using hx₀⟩
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt hinv_ne ?_ ?_
  · intro y hy
    have hy_pos : 0 < y := inv_subset_Ioi_zero hI_pos hy
    have hy_inv_pos : 0 < y⁻¹ := inv_pos.mpr hy_pos
    have hle : y⁻¹ ≤ sSup I := le_csSup hI_bdd hy
    simpa using (inv_le_inv₀ hsSup_pos hy_inv_pos).mpr hle
  · intro w hw
    have hw_pos : 0 < w := lt_trans (inv_pos.mpr hsSup_pos) hw
    have hw_inv : w⁻¹ < sSup I := by
      simpa using (inv_lt_inv₀ hw_pos (inv_pos.mpr hsSup_pos)).mpr hw
    obtain ⟨x, hx, hx_gt⟩ := exists_lt_of_lt_csSup ⟨x₀, hx₀⟩ hw_inv
    refine ⟨x⁻¹, by simpa using hx, ?_⟩
    simpa using (inv_lt_inv₀ (hI_pos hx) (inv_pos.mpr hw_pos)).mpr hx_gt

/-- Infimum of the pointwise inverse of a nonempty subset $I \subseteq (0, \infty)$ not bounded
above: $\inf(I^{-1}) = 0$. -/
theorem sInf_inv_of_not_bddAbove {I : Set ℝ} (hI_pos : I ⊆ Set.Ioi 0) (hI_ne : I.Nonempty)
    (hI_unbdd : ¬ BddAbove I) :
    sInf I⁻¹ = 0 := by
  obtain ⟨x₀, hx₀⟩ := hI_ne
  have hinv_ne : I⁻¹.Nonempty := ⟨x₀⁻¹, by simpa using hx₀⟩
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt hinv_ne ?_ ?_
  · intro y hy
    exact (inv_subset_Ioi_zero hI_pos hy).le
  · intro w hw
    obtain ⟨x, hx, hx_gt⟩ := not_bddAbove_iff.mp hI_unbdd w⁻¹
    refine ⟨x⁻¹, by simpa using hx, ?_⟩
    simpa using (inv_lt_inv₀ (hI_pos hx) (inv_pos.mpr hw)).mpr hx_gt

/-- Quotient formula $\inf(I \cdot I^{-1}) = \inf I / \sup I$ for a nonempty bounded-above subset
$I \subseteq (0, \infty)$. -/
theorem sInf_mul_inv_eq_div {I : Set ℝ} (hI_pos : I ⊆ Set.Ioi 0) (hI_ne : I.Nonempty)
    (hI_bdd : BddAbove I) :
    sInf (I * I⁻¹) = sInf I / sSup I := by
  obtain ⟨x₀, hx₀⟩ := hI_ne
  have hinv_ne : I⁻¹.Nonempty := ⟨x₀⁻¹, by simpa using hx₀⟩
  rw [sInf_mul_pos hI_pos ⟨x₀, hx₀⟩ (inv_subset_Ioi_zero hI_pos) hinv_ne,
    sInf_inv_of_bddAbove hI_pos ⟨x₀, hx₀⟩ hI_bdd, div_eq_mul_inv]

/-- Characterization of $\inf(I \cdot I^{-1}) = 0$ for nonempty $I \subseteq (0, \infty)$: the
infimum vanishes if and only if $\inf I = 0$ or $I$ is not bounded above. -/
theorem sInf_mul_inv_eq_zero_iff {I : Set ℝ} (hI_pos : I ⊆ Set.Ioi 0) (hI_ne : I.Nonempty) :
    sInf (I * I⁻¹) = 0 ↔ sInf I = 0 ∨ ¬ BddAbove I := by
  obtain ⟨x₀, hx₀⟩ := hI_ne
  have hinv_ne : I⁻¹.Nonempty := ⟨x₀⁻¹, by simpa using hx₀⟩
  rw [sInf_mul_pos hI_pos ⟨x₀, hx₀⟩ (inv_subset_Ioi_zero hI_pos) hinv_ne, mul_eq_zero]
  by_cases hbdd : BddAbove I
  · rw [sInf_inv_of_bddAbove hI_pos ⟨x₀, hx₀⟩ hbdd]
    have hsSup_pos : 0 < sSup I := lt_of_lt_of_le (hI_pos hx₀) (le_csSup hbdd hx₀)
    have hinv_ne_zero : (sSup I)⁻¹ ≠ 0 := inv_ne_zero hsSup_pos.ne'
    simp [hbdd, hinv_ne_zero]
  · rw [sInf_inv_of_not_bddAbove hI_pos ⟨x₀, hx₀⟩ hbdd]
    simp [hbdd]

/-- Nonnegativity $0 \le \inf(I \cdot I^{-1})$ for nonempty $I \subseteq (0, \infty)$. -/
theorem sInf_mul_inv_nonneg {I : Set ℝ} (hI_pos : I ⊆ Set.Ioi 0) (hI_ne : I.Nonempty) :
    0 ≤ sInf (I * I⁻¹) := by
  obtain ⟨x₀, hx₀⟩ := hI_ne
  have hinv_ne : I⁻¹.Nonempty := ⟨x₀⁻¹, by simpa using hx₀⟩
  exact le_csInf (Set.Nonempty.mul ⟨x₀, hx₀⟩ hinv_ne)
    fun _ hz ↦ (mul_subset_Ioi_zero hI_pos (inv_subset_Ioi_zero hI_pos) hz).le

/-- Upper bound $\inf(I \cdot I^{-1}) \le 1$ for nonempty $I \subseteq (0, \infty)$. -/
theorem sInf_mul_inv_le_one {I : Set ℝ} (hI_pos : I ⊆ Set.Ioi 0) (hI_ne : I.Nonempty) :
    sInf (I * I⁻¹) ≤ 1 := by
  obtain ⟨x₀, hx₀⟩ := hI_ne
  have h1 : (1 : ℝ) ∈ I * I⁻¹ :=
    ⟨x₀, hx₀, x₀⁻¹, by simpa using hx₀, mul_inv_cancel₀ (hI_pos hx₀).ne'⟩
  exact csInf_le (bddBelow_of_subset_Ioi_zero
    (mul_subset_Ioi_zero hI_pos (inv_subset_Ioi_zero hI_pos))) h1

/-- Commutation of real power and self-quotient set: $I^t \cdot (I^t)^{-1} = (I \cdot I^{-1})^t$
for $I \subseteq (0, \infty)$ and $t > 0$. -/
theorem intervalRpow_mul_inv {I : Set ℝ} {t : ℝ} (hI_pos : I ⊆ Set.Ioi 0) (ht : 0 < t) :
    intervalRpow I t * (intervalRpow I t)⁻¹ = intervalRpow (I * I⁻¹) t := by
  ext z
  constructor
  · rintro ⟨u, ⟨x, hx, rfl⟩, v, hv, rfl⟩
    have hv_pos : 0 < v := inv_subset_Ioi_zero (intervalRpow_subset_Ioi_zero hI_pos t) hv
    rcases hv with ⟨y, hy, hy_eq⟩
    have hy_pos : 0 < y := hI_pos hy
    have hv_root : (v ^ (1 / t))⁻¹ = y := by
      rw [← Real.inv_rpow hv_pos.le, ← hy_eq]
      dsimp only
      rw [← Real.rpow_mul hy_pos.le, mul_one_div_cancel ht.ne', Real.rpow_one]
    have hv_mem : v ^ (1 / t) ∈ I⁻¹ := by
      change (v ^ (1 / t))⁻¹ ∈ I
      rw [hv_root]
      exact hy
    refine ⟨x * v ^ (1 / t), ⟨x, hx, v ^ (1 / t), hv_mem, rfl⟩, ?_⟩
    dsimp only
    rw [Real.mul_rpow (hI_pos hx).le (Real.rpow_pos_of_pos hv_pos _).le,
      ← Real.rpow_mul hv_pos.le, one_div_mul_cancel ht.ne', Real.rpow_one]
  · rintro ⟨w, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    have hx_pos : 0 < x := hI_pos hx
    have hy_pos : 0 < y := inv_subset_Ioi_zero hI_pos hy
    have hyt_mem : y ^ t ∈ (intervalRpow I t)⁻¹ := by
      change (y ^ t)⁻¹ ∈ intervalRpow I t
      refine ⟨y⁻¹, hy, ?_⟩
      exact Real.inv_rpow hy_pos.le t
    exact ⟨x ^ t, ⟨x, hx, rfl⟩, y ^ t, hyt_mem, (Real.mul_rpow hx_pos.le hy_pos.le).symm⟩

end Papers.arxiv_2408_07658
