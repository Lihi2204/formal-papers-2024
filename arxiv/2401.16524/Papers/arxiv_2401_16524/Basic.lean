module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Helder Rojas and Artem Logachov,
"Central Limit Theorem on Symmetric Kullback-Leibler (KL) Divergence",
arXiv:2401.16524 (v1), https://arxiv.org/abs/2401.16524v1.
Original paper copyright (c) 2024 Helder Rojas and Artem Logachov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import Mathlib.Probability.ConditionalProbability

import TauCeti.InformationTheory.KullbackLeibler.Basic

/-!
# Symmetric Kullback–Leibler Divergence Estimators and Two-Group Foundations

This module formalizes the foundational definitions, measure-theoretic bridges, extremal
probability bounds, two-group conditional distributions, and plug-in empirical estimators for
symmetric Kullback–Leibler (Jeffreys) divergence on finite alphabets (`arXiv:2401.16524v1`,
Section 1).

## Main declarations

- **Discrete KL and symmetric KL (Jeffreys) divergences**:
  `Papers.arxiv_2401_16524.klDivVec`, `Papers.arxiv_2401_16524.klDivVec_def`,
  `Papers.arxiv_2401_16524.klDivVec_self`, `Papers.arxiv_2401_16524.klDivVec_nonneg`,
  `Papers.arxiv_2401_16524.symKLDivVec`, `Papers.arxiv_2401_16524.symKLDivVec_def`,
  `Papers.arxiv_2401_16524.symKLDivVec_comm`, `Papers.arxiv_2401_16524.symKLDivVec_self`,
  `Papers.arxiv_2401_16524.symKLDivVec_eq_add`, `Papers.arxiv_2401_16524.symKLDivVec_nonneg`,
  `Papers.arxiv_2401_16524.symKLDivVec_eq_zero_iff`,
  `Papers.arxiv_2401_16524.klDiv_ne_top_of_pos`,
  `Papers.arxiv_2401_16524.toReal_klDiv_eq_klDivVec`,
  `Papers.arxiv_2401_16524.toReal_jeffreysDiv_eq_symKLDivVec`.
- **Extremal probability parameters**:
  `Papers.arxiv_2401_16524.probMin`, `Papers.arxiv_2401_16524.probMin_def`,
  `Papers.arxiv_2401_16524.probMax`, `Papers.arxiv_2401_16524.probMax_def`,
  `Papers.arxiv_2401_16524.probMin_le`, `Papers.arxiv_2401_16524.le_probMax`,
  `Papers.arxiv_2401_16524.exists_eq_probMin`, `Papers.arxiv_2401_16524.exists_eq_probMax`,
  `Papers.arxiv_2401_16524.probMin_le_probMax`, `Papers.arxiv_2401_16524.probMin_nonneg`,
  `Papers.arxiv_2401_16524.probMin_pos_iff`, `Papers.arxiv_2401_16524.probMax_pos_of_pos`,
  `Papers.arxiv_2401_16524.probMax_le_one`,
  `Papers.arxiv_2401_16524.half_le_max_mul_probMax_sub_probMin`.
- **Two-group conditional laws and empirical estimators**:
  `Papers.arxiv_2401_16524.probOne`, `Papers.arxiv_2401_16524.probZero`,
  `Papers.arxiv_2401_16524.condProbOne`, `Papers.arxiv_2401_16524.condProbZero`,
  `Papers.arxiv_2401_16524.probOne_add_probZero`,
  `Papers.arxiv_2401_16524.half_le_max_probOne_probZero`,
  `Papers.arxiv_2401_16524.condProbOne_eq_div`, `Papers.arxiv_2401_16524.condProbZero_eq_div`,
  `Papers.arxiv_2401_16524.mul_condProbOne`, `Papers.arxiv_2401_16524.mul_condProbZero`,
  `Papers.arxiv_2401_16524.sum_condProbOne`, `Papers.arxiv_2401_16524.sum_condProbZero`,
  `Papers.arxiv_2401_16524.toReal_jeffreysDiv_cond_map_eq`,
  `Papers.arxiv_2401_16524.empGroupOne`, `Papers.arxiv_2401_16524.empGroupZero`,
  `Papers.arxiv_2401_16524.empJointOne`, `Papers.arxiv_2401_16524.empJointZero`,
  `Papers.arxiv_2401_16524.empProbOne`, `Papers.arxiv_2401_16524.empProbZero`,
  `Papers.arxiv_2401_16524.symKLEstimator`, `Papers.arxiv_2401_16524.symKLError`,
  `Papers.arxiv_2401_16524.empProbOne_eq_empJointOne_div`,
  `Papers.arxiv_2401_16524.empProbZero_eq_empJointZero_div`,
  `Papers.arxiv_2401_16524.empGroupOne_add_empGroupZero`,
  `Papers.arxiv_2401_16524.sum_empJointOne`, `Papers.arxiv_2401_16524.sum_empJointZero`,
  `Papers.arxiv_2401_16524.sum_empProbOne`, `Papers.arxiv_2401_16524.sum_empProbZero`,
  `Papers.arxiv_2401_16524.measurable_symKLEstimator`,
  `Papers.arxiv_2401_16524.measurable_symKLError`.

## Source correspondence

- Section 1 of `arXiv:2401.16524v1`, discrete KL and symmetric KL (Jeffreys) divergences:
  `Papers.arxiv_2401_16524.klDivVec`, `Papers.arxiv_2401_16524.symKLDivVec`,
  `Papers.arxiv_2401_16524.symKLDivVec_eq_add`,
  `Papers.arxiv_2401_16524.toReal_klDiv_eq_klDivVec`,
  `Papers.arxiv_2401_16524.toReal_jeffreysDiv_eq_symKLDivVec`.
- Section 1 of `arXiv:2401.16524v1`, conditional laws $p_j = \mathbf{P}(X = a_j \mid Y = 1)$ and
  $q_j = \mathbf{P}(X = a_j \mid Y = 0)$: `Papers.arxiv_2401_16524.probOne`,
  `Papers.arxiv_2401_16524.probZero`, `Papers.arxiv_2401_16524.condProbOne`,
  `Papers.arxiv_2401_16524.condProbZero`,
  `Papers.arxiv_2401_16524.toReal_jeffreysDiv_cond_map_eq`.
- Equation: `Papers.arxiv_2401_16524.empProbOne`,
  `Papers.arxiv_2401_16524.empProbZero`, `Papers.arxiv_2401_16524.empJointOne`,
  `Papers.arxiv_2401_16524.empJointZero`.
- Equation: `Papers.arxiv_2401_16524.empGroupOne`,
  `Papers.arxiv_2401_16524.empGroupZero`.
- Equation and estimation error $\eta_n$:
  `Papers.arxiv_2401_16524.symKLEstimator`, `Papers.arxiv_2401_16524.symKLError`.
- Auxiliary extremal parameters $p_{\min}, p_{\max}, q_{\min}, q_{\max}$ in :
  `Papers.arxiv_2401_16524.probMin`, `Papers.arxiv_2401_16524.probMax`.

## Formalization Notes

- At the end of , $p_{\max}$, $q_{\min}$, and $q_{\max}$ are all printed as
  $\min_{1 \le j \le r} p_j$, whereas the proof uses $\max_{1 \le j \le r} p_j$ and the
  corresponding minimum and maximum of $q_j$; `Papers.arxiv_2401_16524.probMin` and
  `Papers.arxiv_2401_16524.probMax` formalize the infimum and supremum of the coordinate range.
-/

public section

namespace Papers.arxiv_2401_16524

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal

/-! ### 1. Discrete KL and symmetric KL (Jeffreys) divergences -/

section DiscreteVec

variable {α : Type*} [Fintype α]

/-- Discrete Kullback–Leibler divergence $\sum_{a} p(a) \log(p(a) / q(a))$ between finite-alphabet
vectors `p` and `q`. -/
noncomputable def klDivVec (p q : α → ℝ) : ℝ :=
  ∑ a : α, p a * Real.log (p a / q a)

/-- Definitional unfolding of `klDivVec`. -/
theorem klDivVec_def (p q : α → ℝ) :
    klDivVec p q = ∑ a : α, p a * Real.log (p a / q a) := by
  rfl

/-- The discrete Kullback–Leibler divergence from any vector `p` to itself is zero. -/
@[simp, grind =]
theorem klDivVec_self (p : α → ℝ) : klDivVec p p = 0 := by
  rw [klDivVec_def]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rcases eq_or_ne (p a) 0 with h0 | hne
  · simp [h0]
  · simp [div_self hne]

/-- **Gibbs' inequality for discrete probability vectors**: if `p` and `q` have strictly positive
coordinates summing to `1`, then `0 ≤ klDivVec p q`. -/
theorem klDivVec_nonneg {p q : α → ℝ} (hp : ∀ a, 0 < p a) (hq : ∀ a, 0 < q a)
    (hp1 : ∑ a, p a = 1) (hq1 : ∑ a, q a = 1) :
    0 ≤ klDivVec p q := by
  have hne : (Finset.univ : Finset α).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at hp1
  have hlog := sum_mul_log_div_le hne (fun a _ ↦ (hp a).le) (fun a _ ↦ hq a)
  rw [hp1, hq1, div_one, Real.log_one, mul_zero] at hlog
  rwa [klDivVec_def]

/-- Discrete symmetric Kullback–Leibler (Jeffreys) divergence
$\sum_{a} (p(a) - q(a)) \log(p(a) / q(a))$ between finite-alphabet vectors `p` and `q`. -/
noncomputable def symKLDivVec (p q : α → ℝ) : ℝ :=
  ∑ a : α, (p a - q a) * Real.log (p a / q a)

/-- Definitional unfolding of `symKLDivVec`. -/
theorem symKLDivVec_def (p q : α → ℝ) :
    symKLDivVec p q = ∑ a : α, (p a - q a) * Real.log (p a / q a) := by
  rfl

/-- The discrete symmetric Kullback–Leibler divergence from any vector `p` to itself is zero. -/
@[simp, grind =]
theorem symKLDivVec_self (p : α → ℝ) : symKLDivVec p p = 0 := by
  simp [symKLDivVec_def]

/-- Symmetry of `symKLDivVec` for strictly positive vectors `p` and `q`. -/
theorem symKLDivVec_comm {p q : α → ℝ} (hp : ∀ a, 0 < p a) (hq : ∀ a, 0 < q a) :
    symKLDivVec p q = symKLDivVec q p := by
  rw [symKLDivVec_def, symKLDivVec_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Real.log_div (hp a).ne' (hq a).ne', Real.log_div (hq a).ne' (hp a).ne']
  ring

/-- Decomposition of `symKLDivVec` as the sum `klDivVec p q + klDivVec q p` for strictly positive
vectors `p` and `q`. -/
theorem symKLDivVec_eq_add {p q : α → ℝ} (hp : ∀ a, 0 < p a) (hq : ∀ a, 0 < q a) :
    symKLDivVec p q = klDivVec p q + klDivVec q p := by
  rw [symKLDivVec_def, klDivVec_def, klDivVec_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Real.log_div (hp a).ne' (hq a).ne', Real.log_div (hq a).ne' (hp a).ne']
  ring

private lemma sub_mul_log_div_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 ≤ (x - y) * Real.log (x / y) := by
  rcases le_total x y with hxy | hyx
  · refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hxy) ?_
    exact Real.log_nonpos (div_pos hx hy).le ((div_le_one hy).2 hxy)
  · exact mul_nonneg (sub_nonneg.2 hyx) (Real.log_nonneg ((one_le_div hy).2 hyx))

private lemma sub_mul_log_div_eq_zero_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x - y) * Real.log (x / y) = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rcases mul_eq_zero.1 h with hsub | hlog
  · exact sub_eq_zero.1 hsub
  · have hpos : 0 < x / y := div_pos hx hy
    rcases Real.log_eq_zero.1 hlog with h0 | h1 | hm1
    · linarith
    · exact (div_eq_one_iff_eq hy.ne').1 h1
    · linarith

/-- Nonnegativity of `symKLDivVec` for strictly positive vectors `p` and `q`. -/
theorem symKLDivVec_nonneg {p q : α → ℝ} (hp : ∀ a, 0 < p a) (hq : ∀ a, 0 < q a) :
    0 ≤ symKLDivVec p q := by
  rw [symKLDivVec_def]
  exact Finset.sum_nonneg fun a _ ↦ sub_mul_log_div_nonneg (hp a) (hq a)

/-- Characterization of vanishing `symKLDivVec` for strictly positive vectors `p` and `q`:
`symKLDivVec p q = 0` holds if and only if `p = q`. -/
theorem symKLDivVec_eq_zero_iff {p q : α → ℝ} (hp : ∀ a, 0 < p a) (hq : ∀ a, 0 < q a) :
    symKLDivVec p q = 0 ↔ p = q := by
  rw [symKLDivVec_def,
    Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ sub_mul_log_div_nonneg (hp a) (hq a)]
  simp_rw [Finset.mem_univ, true_implies, funext_iff]
  exact forall_congr' fun a ↦ sub_mul_log_div_eq_zero_iff (hp a) (hq a)

end DiscreteVec

section MeasureBridge

variable {α : Type*} [MeasurableSpace α]

private lemma ac_of_singleton_measureReal_pos {μ ν : Measure α} (hν : ∀ a, 0 < ν.real {a}) :
    μ ≪ ν := by
  intro s hs
  have hempty : s = ∅ := by
    ext a
    simp only [mem_empty_iff_false, iff_false]
    intro ha
    have h0 : ν {a} = 0 := measure_mono_null (singleton_subset_iff.2 ha) hs
    exact (hν a).ne' (by simp [Measure.real, h0])
  simp [hempty]

variable [MeasurableSingletonClass α]

/-- On a finite measurable singleton space, `klDiv μ ν` is finite whenever `μ` is a finite measure
and every singleton has strictly positive real `ν`-mass. -/
theorem klDiv_ne_top_of_pos [Finite α] {μ ν : Measure α} [IsFiniteMeasure μ]
    (hν : ∀ a, 0 < ν.real {a}) :
    klDiv μ ν ≠ ∞ :=
  klDiv_ne_top (ac_of_singleton_measureReal_pos hν) Integrable.of_finite

/-- On a finite measurable singleton space, the real-valued Kullback–Leibler divergence between
probability measures `μ` and `ν` with strictly positive singleton `ν`-masses agrees with
`klDivVec` on their singleton probability vectors. -/
theorem toReal_klDiv_eq_klDivVec [Fintype α] {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hν : ∀ a, 0 < ν.real {a}) :
    (klDiv μ ν).toReal = klDivVec (fun a ↦ μ.real {a}) (fun a ↦ ν.real {a}) := by
  rw [toReal_klDiv_of_measure_eq (ac_of_singleton_measureReal_pos hν) (by simp),
    integral_fintype Integrable.of_finite, klDivVec_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hν0 : ν {a} ≠ 0 := by
    intro h0
    exact (hν a).ne' (by simp [Measure.real, h0])
  rw [smul_eq_mul, Measure.llr_eq_log_real_div_real_singleton μ ν a hν0 (measure_ne_top ν {a})]

/-- On a finite measurable singleton space, the real-valued Jeffreys divergence between probability
measures `μ` and `ν` with strictly positive singleton masses agrees with `symKLDivVec` on their
singleton probability vectors. -/
theorem toReal_jeffreysDiv_eq_symKLDivVec [Fintype α] {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ a, 0 < μ.real {a}) (hν : ∀ a, 0 < ν.real {a}) :
    (jeffreysDiv μ ν).toReal = symKLDivVec (fun a ↦ μ.real {a}) (fun a ↦ ν.real {a}) := by
  rw [jeffreysDiv_def, ENNReal.toReal_add (klDiv_ne_top_of_pos hν) (klDiv_ne_top_of_pos hμ),
    toReal_klDiv_eq_klDivVec hν, toReal_klDiv_eq_klDivVec hμ, symKLDivVec_eq_add hμ hν]

end MeasureBridge

/-! ### 2. Extremal probability parameters -/

section ExtremalDefs

variable {α : Type*}

/-- Minimum coordinate value `sInf (Set.range p)` of a real-valued vector `p : α → ℝ`. -/
noncomputable def probMin (p : α → ℝ) : ℝ :=
  sInf (Set.range p)

/-- Definitional unfolding of `probMin`. -/
theorem probMin_def (p : α → ℝ) : probMin p = sInf (Set.range p) := by
  rfl

/-- Maximum coordinate value `sSup (Set.range p)` of a real-valued vector `p : α → ℝ`. -/
noncomputable def probMax (p : α → ℝ) : ℝ :=
  sSup (Set.range p)

/-- Definitional unfolding of `probMax`. -/
theorem probMax_def (p : α → ℝ) : probMax p = sSup (Set.range p) := by
  rfl

end ExtremalDefs

section ExtremalFinite

variable {α : Type*} [Finite α]

/-- Every coordinate `p a` of a vector on a finite type is bounded below by `probMin p`. -/
theorem probMin_le (p : α → ℝ) (a : α) : probMin p ≤ p a :=
  csInf_le (Set.finite_range p).bddBelow (Set.mem_range_self a)

/-- Every coordinate `p a` of a vector on a finite type is bounded above by `probMax p`. -/
theorem le_probMax (p : α → ℝ) (a : α) : p a ≤ probMax p :=
  le_csSup (Set.finite_range p).bddAbove (Set.mem_range_self a)

section Nonempty

variable [Nonempty α]

/-- On a nonempty finite type, `probMin p` is attained at some coordinate `a : α`. -/
theorem exists_eq_probMin (p : α → ℝ) : ∃ a : α, p a = probMin p :=
  (Set.finite_range p).isCompact.sInf_mem (Set.range_nonempty p)

/-- On a nonempty finite type, `probMax p` is attained at some coordinate `a : α`. -/
theorem exists_eq_probMax (p : α → ℝ) : ∃ a : α, p a = probMax p :=
  (Set.finite_range p).isCompact.sSup_mem (Set.range_nonempty p)

/-- On a nonempty finite type, `probMin p ≤ probMax p`. -/
theorem probMin_le_probMax (p : α → ℝ) : probMin p ≤ probMax p :=
  let ⟨a⟩ := ‹Nonempty α›
  (probMin_le p a).trans (le_probMax p a)

/-- On a nonempty finite type, `probMin p` is nonnegative whenever all coordinates of `p` are
nonnegative. -/
theorem probMin_nonneg {p : α → ℝ} (hp0 : ∀ a, 0 ≤ p a) : 0 ≤ probMin p := by
  obtain ⟨a, ha⟩ := exists_eq_probMin p
  rw [← ha]
  exact hp0 a

/-- On a nonempty finite type, `0 < probMin p` if and only if every coordinate `p a` is strictly
positive. -/
theorem probMin_pos_iff {p : α → ℝ} : 0 < probMin p ↔ ∀ a, 0 < p a := by
  refine ⟨fun h a ↦ h.trans_le (probMin_le p a), fun h ↦ ?_⟩
  obtain ⟨a, ha⟩ := exists_eq_probMin p
  rw [← ha]
  exact h a

/-- On a nonempty finite type, if every coordinate of `p` is strictly positive, then
`0 < probMax p`. -/
theorem probMax_pos_of_pos {p : α → ℝ} (hp : ∀ a, 0 < p a) : 0 < probMax p :=
  (probMin_pos_iff.2 hp).trans_le (probMin_le_probMax p)

/-- For any vector `p` on a nonempty finite type and any `c ≥ 0`,
`1 / 2 ≤ max (c * probMax p) (1 - c * probMin p)`. -/
theorem half_le_max_mul_probMax_sub_probMin (p : α → ℝ) {c : ℝ} (hc0 : 0 ≤ c) :
    (1 / 2 : ℝ) ≤ max (c * probMax p) (1 - c * probMin p) := by
  have hle : c * probMin p ≤ c * probMax p := mul_le_mul_of_nonneg_left (probMin_le_probMax p) hc0
  have h1 : c * probMax p ≤ max (c * probMax p) (1 - c * probMin p) := le_max_left _ _
  have h2 : 1 - c * probMin p ≤ max (c * probMax p) (1 - c * probMin p) := le_max_right _ _
  linarith

end Nonempty

end ExtremalFinite

/-- For a probability vector `p` on a finite type (`∀ a, 0 ≤ p a` and `∑ a, p a = 1`),
`probMax p ≤ 1`. -/
theorem probMax_le_one {α : Type*} [Fintype α] {p : α → ℝ}
    (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) :
    probMax p ≤ 1 := by
  have hne : Nonempty α := by
    by_contra! h
    simp at hp1
  obtain ⟨a, ha⟩ := exists_eq_probMax p
  rw [← ha, ← hp1]
  exact Finset.single_le_sum (fun b _ ↦ hp0 b) (Finset.mem_univ a)

/-! ### 3. Two-group conditional laws and empirical estimators -/

section PopulationTwoGroup

variable {Ω α : Type*} [MeasurableSpace Ω]

/-- Population probability `P.real {ω | Y 0 ω = 1}` of group `1`. -/
noncomputable def probOne (Y : ℕ → Ω → Fin 2) (P : Measure Ω) : ℝ :=
  P.real {ω | Y 0 ω = 1}

/-- Definitional unfolding of `probOne`. -/
theorem probOne_def (Y : ℕ → Ω → Fin 2) (P : Measure Ω) :
    probOne Y P = P.real {ω | Y 0 ω = 1} := by
  rfl

/-- Population probability `P.real {ω | Y 0 ω = 0}` of group `0`. -/
noncomputable def probZero (Y : ℕ → Ω → Fin 2) (P : Measure Ω) : ℝ :=
  P.real {ω | Y 0 ω = 0}

/-- Definitional unfolding of `probZero`. -/
theorem probZero_def (Y : ℕ → Ω → Fin 2) (P : Measure Ω) :
    probZero Y P = P.real {ω | Y 0 ω = 0} := by
  rfl

/-- Conditional probability `(P[|{ω | Y 0 ω = 1}]).real {ω | X 0 ω = a}` of observing `a` given
group `1`. -/
noncomputable def condProbOne (X : ℕ → Ω → α) (Y : ℕ → Ω → Fin 2) (P : Measure Ω) (a : α) : ℝ :=
  (P[|{ω | Y 0 ω = 1}]).real {ω | X 0 ω = a}

/-- Definitional unfolding of `condProbOne`. -/
theorem condProbOne_def (X : ℕ → Ω → α) (Y : ℕ → Ω → Fin 2) (P : Measure Ω) (a : α) :
    condProbOne X Y P a = (P[|{ω | Y 0 ω = 1}]).real {ω | X 0 ω = a} := by
  rfl

/-- Conditional probability `(P[|{ω | Y 0 ω = 0}]).real {ω | X 0 ω = a}` of observing `a` given
group `0`. -/
noncomputable def condProbZero (X : ℕ → Ω → α) (Y : ℕ → Ω → Fin 2) (P : Measure Ω) (a : α) : ℝ :=
  (P[|{ω | Y 0 ω = 0}]).real {ω | X 0 ω = a}

/-- Definitional unfolding of `condProbZero`. -/
theorem condProbZero_def (X : ℕ → Ω → α) (Y : ℕ → Ω → Fin 2) (P : Measure Ω) (a : α) :
    condProbZero X Y P a = (P[|{ω | Y 0 ω = 0}]).real {ω | X 0 ω = a} := by
  rfl

/-- `probOne Y P` is nonnegative. -/
theorem probOne_nonneg (Y : ℕ → Ω → Fin 2) (P : Measure Ω) : 0 ≤ probOne Y P :=
  measureReal_nonneg

/-- `probZero Y P` is nonnegative. -/
theorem probZero_nonneg (Y : ℕ → Ω → Fin 2) (P : Measure Ω) : 0 ≤ probZero Y P :=
  measureReal_nonneg

/-- Under a probability measure `P`, `probOne Y P ≤ 1`. -/
theorem probOne_le_one (Y : ℕ → Ω → Fin 2) (P : Measure Ω) [IsProbabilityMeasure P] :
    probOne Y P ≤ 1 :=
  measureReal_le_one

/-- Under a probability measure `P`, `probZero Y P ≤ 1`. -/
theorem probZero_le_one (Y : ℕ → Ω → Fin 2) (P : Measure Ω) [IsProbabilityMeasure P] :
    probZero Y P ≤ 1 :=
  measureReal_le_one

/-- Under a probability measure `P`, if `Y 0` is measurable, then
`probOne Y P + probZero Y P = 1`. -/
theorem probOne_add_probZero {Y : ℕ → Ω → Fin 2} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : Measurable (Y 0)) :
    probOne Y P + probZero Y P = 1 := by
  have hm0 : MeasurableSet {ω | Y 0 ω = 0} := hY (measurableSet_singleton 0)
  have hdisj : Disjoint {ω | Y 0 ω = 1} {ω | Y 0 ω = 0} :=
    Set.disjoint_left.2 fun ω (h1 : Y 0 ω = 1) (h0 : Y 0 ω = 0) ↦
      absurd (h1.symm.trans h0) (by decide)
  have hunion : {ω | Y 0 ω = 1} ∪ {ω | Y 0 ω = 0} = Set.univ := by
    ext ω
    simp only [mem_union, mem_univ, iff_true]
    change Y 0 ω = 1 ∨ Y 0 ω = 0
    match Y 0 ω with
    | 0 => exact Or.inr rfl
    | 1 => exact Or.inl rfl
  rw [probOne_def, probZero_def, ← measureReal_union hdisj hm0, hunion, probReal_univ]

/-- Under a probability measure `P`, if `Y 0` is measurable, then at least one of the two group
probabilities is at least `1 / 2`. -/
theorem half_le_max_probOne_probZero {Y : ℕ → Ω → Fin 2} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : Measurable (Y 0)) :
    (1 / 2 : ℝ) ≤ max (probOne Y P) (probZero Y P) := by
  have hsum := probOne_add_probZero (P := P) hY
  have h1 : probOne Y P ≤ max (probOne Y P) (probZero Y P) := le_max_left _ _
  have h0 : probZero Y P ≤ max (probOne Y P) (probZero Y P) := le_max_right _ _
  linarith

/-- `condProbOne X Y P a` is nonnegative. -/
theorem condProbOne_nonneg (X : ℕ → Ω → α) (Y : ℕ → Ω → Fin 2) (P : Measure Ω) (a : α) :
    0 ≤ condProbOne X Y P a :=
  measureReal_nonneg

/-- `condProbZero X Y P a` is nonnegative. -/
theorem condProbZero_nonneg (X : ℕ → Ω → α) (Y : ℕ → Ω → Fin 2) (P : Measure Ω) (a : α) :
    0 ≤ condProbZero X Y P a :=
  measureReal_nonneg

/-- Ratio representation of `condProbOne`: when `Y 0` is measurable,
`condProbOne X Y P a = P.real {ω | X 0 ω = a ∧ Y 0 ω = 1} / probOne Y P`. -/
theorem condProbOne_eq_div {X : ℕ → Ω → α} {Y : ℕ → Ω → Fin 2} {P : Measure Ω}
    (hY : Measurable (Y 0)) (a : α) :
    condProbOne X Y P a = P.real {ω | X 0 ω = a ∧ Y 0 ω = 1} / probOne Y P := by
  have hm1 : MeasurableSet {ω | Y 0 ω = 1} := hY (measurableSet_singleton 1)
  have hinter : {ω | Y 0 ω = 1} ∩ {ω | X 0 ω = a} = {ω | X 0 ω = a ∧ Y 0 ω = 1} := by
    ext ω; exact and_comm
  rw [condProbOne_def, probOne_def, Measure.real, Measure.real, Measure.real,
    cond_apply hm1, hinter, ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div]

/-- Ratio representation of `condProbZero`: when `Y 0` is measurable,
`condProbZero X Y P a = P.real {ω | X 0 ω = a ∧ Y 0 ω = 0} / probZero Y P`. -/
theorem condProbZero_eq_div {X : ℕ → Ω → α} {Y : ℕ → Ω → Fin 2} {P : Measure Ω}
    (hY : Measurable (Y 0)) (a : α) :
    condProbZero X Y P a = P.real {ω | X 0 ω = a ∧ Y 0 ω = 0} / probZero Y P := by
  have hm0 : MeasurableSet {ω | Y 0 ω = 0} := hY (measurableSet_singleton 0)
  have hinter : {ω | Y 0 ω = 0} ∩ {ω | X 0 ω = a} = {ω | X 0 ω = a ∧ Y 0 ω = 0} := by
    ext ω; exact and_comm
  rw [condProbZero_def, probZero_def, Measure.real, Measure.real, Measure.real,
    cond_apply hm0, hinter, ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div]

/-- Joint probability identity `probOne Y P * condProbOne X Y P a = P.real {X 0 = a ∧ Y 0 = 1}`
when `Y 0` is measurable and `0 < probOne Y P`. -/
theorem mul_condProbOne {X : ℕ → Ω → α} {Y : ℕ → Ω → Fin 2} {P : Measure Ω}
    (hY : Measurable (Y 0)) (hp : 0 < probOne Y P) (a : α) :
    probOne Y P * condProbOne X Y P a = P.real {ω | X 0 ω = a ∧ Y 0 ω = 1} := by
  rw [condProbOne_eq_div hY, mul_div_cancel₀ _ hp.ne']

/-- Joint probability identity `probZero Y P * condProbZero X Y P a = P.real {X 0 = a ∧ Y 0 = 0}`
when `Y 0` is measurable and `0 < probZero Y P`. -/
theorem mul_condProbZero {X : ℕ → Ω → α} {Y : ℕ → Ω → Fin 2} {P : Measure Ω}
    (hY : Measurable (Y 0)) (hq : 0 < probZero Y P) (a : α) :
    probZero Y P * condProbZero X Y P a = P.real {ω | X 0 ω = a ∧ Y 0 ω = 0} := by
  rw [condProbZero_eq_div hY, mul_div_cancel₀ _ hq.ne']

private lemma isProbabilityMeasure_cond_of_measureReal_pos {s : Set Ω} {P : Measure Ω}
    (hs : 0 < P.real s) : IsProbabilityMeasure (P[|s]) := by
  have h0 : P s ≠ 0 := by
    intro h
    exact hs.ne' (by simp [Measure.real, h])
  have htop : P s ≠ ∞ := by
    intro h
    exact hs.ne' (by simp [Measure.real, h])
  exact cond_isProbabilityMeasure_of_finite h0 htop

private lemma sum_measureReal_singleton_eq_one [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] :
    ∑ a : α, μ.real {a} = 1 := by
  classical
  have hunion : (⋃ a ∈ (Finset.univ : Finset α), ({a} : Set α)) = Set.univ := by
    ext a; simp
  have hdisj : ((Finset.univ : Finset α) : Set α).PairwiseDisjoint fun a : α ↦ ({a} : Set α) :=
    fun a _ b _ hab ↦ Set.disjoint_singleton.2 hab
  rw [← measureReal_biUnion_finset hdisj (fun a _ ↦ measurableSet_singleton a),
    hunion, probReal_univ]

/-- When `0 < probOne Y P` and `X 0` is measurable into a finite measurable singleton space,
`condProbOne X Y P` sums to `1`. -/
theorem sum_condProbOne [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {X : ℕ → Ω → α} {Y : ℕ → Ω → Fin 2} {P : Measure Ω}
    (hX : Measurable (X 0)) (hp : 0 < probOne Y P) :
    ∑ a : α, condProbOne X Y P a = 1 := by
  have hcond : IsProbabilityMeasure (P[|{ω | Y 0 ω = 1}]) :=
    isProbabilityMeasure_cond_of_measureReal_pos hp
  have hmap : IsProbabilityMeasure ((P[|{ω | Y 0 ω = 1}]).map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 hcond
  have hterm (a : α) :
      condProbOne X Y P a = ((P[|{ω | Y 0 ω = 1}]).map (X 0)).real {a} := by
    rw [condProbOne_def, map_measureReal_apply hX (measurableSet_singleton a)]
    rfl
  simp_rw [hterm]
  exact sum_measureReal_singleton_eq_one ((P[|{ω | Y 0 ω = 1}]).map (X 0))

/-- When `0 < probZero Y P` and `X 0` is measurable into a finite measurable singleton space,
`condProbZero X Y P` sums to `1`. -/
theorem sum_condProbZero [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {X : ℕ → Ω → α} {Y : ℕ → Ω → Fin 2} {P : Measure Ω}
    (hX : Measurable (X 0)) (hq : 0 < probZero Y P) :
    ∑ a : α, condProbZero X Y P a = 1 := by
  have hcond : IsProbabilityMeasure (P[|{ω | Y 0 ω = 0}]) :=
    isProbabilityMeasure_cond_of_measureReal_pos hq
  have hmap : IsProbabilityMeasure ((P[|{ω | Y 0 ω = 0}]).map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 hcond
  have hterm (a : α) :
      condProbZero X Y P a = ((P[|{ω | Y 0 ω = 0}]).map (X 0)).real {a} := by
    rw [condProbZero_def, map_measureReal_apply hX (measurableSet_singleton a)]
    rfl
  simp_rw [hterm]
  exact sum_measureReal_singleton_eq_one ((P[|{ω | Y 0 ω = 0}]).map (X 0))

/-- Bridge between measure-theoretic `InformationTheory.jeffreysDiv` of the conditional pushforward
laws of `X 0` given `Y 0 = 1` and `Y 0 = 0` and discrete `InformationTheory.symKLDivVec` of
`condProbOne` and `condProbZero`. -/
theorem toReal_jeffreysDiv_cond_map_eq [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {X : ℕ → Ω → α} {Y : ℕ → Ω → Fin 2} {P : Measure Ω}
    (hX : Measurable (X 0)) (hpVec : ∀ a, 0 < condProbOne X Y P a)
    (hqVec : ∀ a, 0 < condProbZero X Y P a) :
    (InformationTheory.jeffreysDiv ((P[|{ω | Y 0 ω = 1}]).map (X 0))
      ((P[|{ω | Y 0 ω = 0}]).map (X 0))).toReal =
      symKLDivVec (condProbOne X Y P) (condProbZero X Y P) := by
  rcases isEmpty_or_nonempty α with hempty | hne
  · have hμ0 : (P[|{ω | Y 0 ω = 1}]).map (X 0) = 0 := by
      ext s; simp [Set.eq_empty_of_isEmpty s]
    have hν0 : (P[|{ω | Y 0 ω = 0}]).map (X 0) = 0 := by
      ext s; simp [Set.eq_empty_of_isEmpty s]
    rw [hμ0, hν0, InformationTheory.jeffreysDiv_self, ENNReal.toReal_zero,
      symKLDivVec_def, Fintype.sum_empty]
  · obtain ⟨a₀⟩ := hne
    have hc1_ne : P[|{ω | Y 0 ω = 1}] ≠ 0 := by
      intro h0
      exact (hpVec a₀).ne' (by simp [condProbOne_def, h0])
    have hc0_ne : P[|{ω | Y 0 ω = 0}] ≠ 0 := by
      intro h0
      exact (hqVec a₀).ne' (by simp [condProbZero_def, h0])
    rw [ne_eq, cond_eq_zero, not_or] at hc1_ne hc0_ne
    have hP1 : IsProbabilityMeasure (P[|{ω | Y 0 ω = 1}]) :=
      cond_isProbabilityMeasure_of_finite hc1_ne.2 hc1_ne.1
    have hP0 : IsProbabilityMeasure (P[|{ω | Y 0 ω = 0}]) :=
      cond_isProbabilityMeasure_of_finite hc0_ne.2 hc0_ne.1
    have hmap1 : IsProbabilityMeasure ((P[|{ω | Y 0 ω = 1}]).map (X 0)) :=
      (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 hP1
    have hmap0 : IsProbabilityMeasure ((P[|{ω | Y 0 ω = 0}]).map (X 0)) :=
      (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 hP0
    have heq1 (a : α) :
        ((P[|{ω | Y 0 ω = 1}]).map (X 0)).real {a} = condProbOne X Y P a := by
      rw [condProbOne_def, map_measureReal_apply hX (measurableSet_singleton a)]
      rfl
    have heq0 (a : α) :
        ((P[|{ω | Y 0 ω = 0}]).map (X 0)).real {a} = condProbZero X Y P a := by
      rw [condProbZero_def, map_measureReal_apply hX (measurableSet_singleton a)]
      rfl
    rw [toReal_jeffreysDiv_eq_symKLDivVec
      (fun a ↦ (heq1 a).symm ▸ hpVec a) (fun a ↦ (heq0 a).symm ▸ hqVec a)]
    simp_rw [heq1, heq0]

end PopulationTwoGroup

section EmpiricalTwoGroup

variable {Ω α : Type*}

/-- Empirical proportion $\hat{p}_n = n^{-1} \sum_{i < n} \mathbf{1}_{\{Y_i = 1\}}$ of group `1`
in the first `n` observations. -/
noncomputable def empGroupOne (Y : ℕ → Ω → Fin 2) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ({ω' | Y i ω' = 1} : Set Ω).indicator 1 ω

/-- Definitional unfolding of `empGroupOne`. -/
theorem empGroupOne_def (Y : ℕ → Ω → Fin 2) (n : ℕ) (ω : Ω) :
    empGroupOne Y n ω =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ({ω' | Y i ω' = 1} : Set Ω).indicator 1 ω := by
  rfl

/-- Empirical proportion $\hat{q}_n = n^{-1} \sum_{i < n} \mathbf{1}_{\{Y_i = 0\}}$ of group `0`
in the first `n` observations. -/
noncomputable def empGroupZero (Y : ℕ → Ω → Fin 2) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ({ω' | Y i ω' = 0} : Set Ω).indicator 1 ω

/-- Definitional unfolding of `empGroupZero`. -/
theorem empGroupZero_def (Y : ℕ → Ω → Fin 2) (n : ℕ) (ω : Ω) :
    empGroupZero Y n ω =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ({ω' | Y i ω' = 0} : Set Ω).indicator 1 ω := by
  rfl

/-- Empirical joint frequency $n^{-1} \sum_{i < n} \mathbf{1}_{\{X_i = a, Y_i = 1\}}$ of outcome
`a` in group `1`. -/
noncomputable def empJointOne (X : ℕ → Ω → α) (Y : ℕ → Ω → Fin 2) (n : ℕ) (ω : Ω) (a : α) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ({ω' | X i ω' = a ∧ Y i ω' = 1} : Set Ω).indicator 1 ω

/-- Definitional unfolding of `empJointOne`. -/
theorem empJointOne_def (X : ℕ → Ω → α) (Y : ℕ → Ω → Fin 2) (n : ℕ) (ω : Ω) (a : α) :
    empJointOne X Y n ω a =
      (n : ℝ)⁻¹ *
        ∑ i ∈ Finset.range n, ({ω' | X i ω' = a ∧ Y i ω' = 1} : Set Ω).indicator 1 ω := by
  rfl

/-- Empirical joint frequency $n^{-1} \sum_{i < n} \mathbf{1}_{\{X_i = a, Y_i = 0\}}$ of outcome
`a` in group `0`. -/
noncomputable def empJointZero (X : ℕ → Ω → α) (Y : ℕ → Ω → Fin 2) (n : ℕ) (ω : Ω) (a : α) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ({ω' | X i ω' = a ∧ Y i ω' = 0} : Set Ω).indicator 1 ω

/-- Definitional unfolding of `empJointZero`. -/
theorem empJointZero_def (X : ℕ → Ω → α) (Y : ℕ → Ω → Fin 2) (n : ℕ) (ω : Ω) (a : α) :
    empJointZero X Y n ω a =
      (n : ℝ)⁻¹ *
        ∑ i ∈ Finset.range n, ({ω' | X i ω' = a ∧ Y i ω' = 0} : Set Ω).indicator 1 ω := by
  rfl

/-- Empirical conditional frequency
$\hat{p}_{a, n} = (\sum_{i < n} \mathbf{1}_{\{X_i = a, Y_i = 1\}}) /
(\sum_{i < n} \mathbf{1}_{\{Y_i = 1\}})$ in group `1`. -/
noncomputable def empProbOne (X : ℕ → Ω → α) (Y : ℕ → Ω → Fin 2) (n : ℕ) (ω : Ω) (a : α) : ℝ :=
  (∑ i ∈ Finset.range n, ({ω' | X i ω' = a ∧ Y i ω' = 1} : Set Ω).indicator 1 ω) /
    (∑ i ∈ Finset.range n, ({ω' | Y i ω' = 1} : Set Ω).indicator 1 ω)

/-- Definitional unfolding of `empProbOne`. -/
theorem empProbOne_def (X : ℕ → Ω → α) (Y : ℕ → Ω → Fin 2) (n : ℕ) (ω : Ω) (a : α) :
    empProbOne X Y n ω a =
      (∑ i ∈ Finset.range n, ({ω' | X i ω' = a ∧ Y i ω' = 1} : Set Ω).indicator 1 ω) /
        (∑ i ∈ Finset.range n, ({ω' | Y i ω' = 1} : Set Ω).indicator 1 ω) := by
  rfl

/-- Empirical conditional frequency
$\hat{q}_{a, n} = (\sum_{i < n} \mathbf{1}_{\{X_i = a, Y_i = 0\}}) /
(\sum_{i < n} \mathbf{1}_{\{Y_i = 0\}})$ in group `0`. -/
noncomputable def empProbZero (X : ℕ → Ω → α) (Y : ℕ → Ω → Fin 2) (n : ℕ) (ω : Ω) (a : α) : ℝ :=
  (∑ i ∈ Finset.range n, ({ω' | X i ω' = a ∧ Y i ω' = 0} : Set Ω).indicator 1 ω) /
    (∑ i ∈ Finset.range n, ({ω' | Y i ω' = 0} : Set Ω).indicator 1 ω)

/-- Definitional unfolding of `empProbZero`. -/
theorem empProbZero_def (X : ℕ → Ω → α) (Y : ℕ → Ω → Fin 2) (n : ℕ) (ω : Ω) (a : α) :
    empProbZero X Y n ω a =
      (∑ i ∈ Finset.range n, ({ω' | X i ω' = a ∧ Y i ω' = 0} : Set Ω).indicator 1 ω) /
        (∑ i ∈ Finset.range n, ({ω' | Y i ω' = 0} : Set Ω).indicator 1 ω) := by
  rfl

/-- Plug-in estimator $\mathcal{D}_{\mathrm{KL}}^{\mathrm{sym}}(\hat{\mathbf{p}}_n \Vert
\hat{\mathbf{q}}_n)$ of the symmetric Kullback–Leibler divergence. -/
noncomputable def symKLEstimator [Fintype α] (X : ℕ → Ω → α) (Y : ℕ → Ω → Fin 2)
    (n : ℕ) (ω : Ω) : ℝ :=
  symKLDivVec (empProbOne X Y n ω) (empProbZero X Y n ω)

/-- Definitional unfolding of `symKLEstimator`. -/
theorem symKLEstimator_def [Fintype α] (X : ℕ → Ω → α) (Y : ℕ → Ω → Fin 2)
    (n : ℕ) (ω : Ω) :
    symKLEstimator X Y n ω =
      symKLDivVec (empProbOne X Y n ω) (empProbZero X Y n ω) := by
  rfl

/-- Estimation error
$\eta_n = \mathcal{D}_{\mathrm{KL}}^{\mathrm{sym}}(\hat{\mathbf{p}}_n \Vert \hat{\mathbf{q}}_n) -
\mathcal{D}_{\mathrm{KL}}^{\mathrm{sym}}(\mathbf{p} \Vert \mathbf{q})$ of the plug-in symmetric
Kullback–Leibler estimator. -/
noncomputable def symKLError [Fintype α] [MeasurableSpace Ω] (X : ℕ → Ω → α)
    (Y : ℕ → Ω → Fin 2) (P : Measure Ω) (n : ℕ) (ω : Ω) : ℝ :=
  symKLEstimator X Y n ω - symKLDivVec (condProbOne X Y P) (condProbZero X Y P)

/-- Definitional unfolding of `symKLError`. -/
theorem symKLError_def [Fintype α] [MeasurableSpace Ω] (X : ℕ → Ω → α)
    (Y : ℕ → Ω → Fin 2) (P : Measure Ω) (n : ℕ) (ω : Ω) :
    symKLError X Y P n ω =
      symKLEstimator X Y n ω -
        symKLDivVec (condProbOne X Y P) (condProbZero X Y P) := by
  rfl

/-- Normalized ratio identity `empProbOne X Y n ω a = empJointOne X Y n ω a / empGroupOne Y n ω`. -/
theorem empProbOne_eq_empJointOne_div (X : ℕ → Ω → α) (Y : ℕ → Ω → Fin 2)
    (n : ℕ) (ω : Ω) (a : α) :
    empProbOne X Y n ω a = empJointOne X Y n ω a / empGroupOne Y n ω := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [empProbOne_def, empJointOne_def, empGroupOne_def]
  · have hn' : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 hn)
    rw [empProbOne_def, empJointOne_def, empGroupOne_def, mul_div_mul_left _ _ hn']

/-- Normalized ratio identity
`empProbZero X Y n ω a = empJointZero X Y n ω a / empGroupZero Y n ω`. -/
theorem empProbZero_eq_empJointZero_div (X : ℕ → Ω → α) (Y : ℕ → Ω → Fin 2)
    (n : ℕ) (ω : Ω) (a : α) :
    empProbZero X Y n ω a = empJointZero X Y n ω a / empGroupZero Y n ω := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [empProbZero_def, empJointZero_def, empGroupZero_def]
  · have hn' : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 hn)
    rw [empProbZero_def, empJointZero_def, empGroupZero_def, mul_div_mul_left _ _ hn']

private lemma indicator_one_nonneg (s : Set Ω) (ω : Ω) :
    0 ≤ s.indicator (1 : Ω → ℝ) ω :=
  Set.indicator_apply_nonneg fun _ ↦ zero_le_one

/-- `empGroupOne Y n ω` is nonnegative. -/
theorem empGroupOne_nonneg (Y : ℕ → Ω → Fin 2) (n : ℕ) (ω : Ω) :
    0 ≤ empGroupOne Y n ω :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun _ _ ↦ indicator_one_nonneg _ ω)

/-- `empGroupZero Y n ω` is nonnegative. -/
theorem empGroupZero_nonneg (Y : ℕ → Ω → Fin 2) (n : ℕ) (ω : Ω) :
    0 ≤ empGroupZero Y n ω :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun _ _ ↦ indicator_one_nonneg _ ω)

/-- `empJointOne X Y n ω a` is nonnegative. -/
theorem empJointOne_nonneg (X : ℕ → Ω → α) (Y : ℕ → Ω → Fin 2) (n : ℕ) (ω : Ω) (a : α) :
    0 ≤ empJointOne X Y n ω a :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun _ _ ↦ indicator_one_nonneg _ ω)

/-- `empJointZero X Y n ω a` is nonnegative. -/
theorem empJointZero_nonneg (X : ℕ → Ω → α) (Y : ℕ → Ω → Fin 2) (n : ℕ) (ω : Ω) (a : α) :
    0 ≤ empJointZero X Y n ω a :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun _ _ ↦ indicator_one_nonneg _ ω)

/-- `empProbOne X Y n ω a` is nonnegative. -/
theorem empProbOne_nonneg (X : ℕ → Ω → α) (Y : ℕ → Ω → Fin 2) (n : ℕ) (ω : Ω) (a : α) :
    0 ≤ empProbOne X Y n ω a :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ indicator_one_nonneg _ ω)
    (Finset.sum_nonneg fun _ _ ↦ indicator_one_nonneg _ ω)

/-- `empProbZero X Y n ω a` is nonnegative. -/
theorem empProbZero_nonneg (X : ℕ → Ω → α) (Y : ℕ → Ω → Fin 2) (n : ℕ) (ω : Ω) (a : α) :
    0 ≤ empProbZero X Y n ω a :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ indicator_one_nonneg _ ω)
    (Finset.sum_nonneg fun _ _ ↦ indicator_one_nonneg _ ω)

/-- For `n ≠ 0`, the empirical proportions of group `1` and group `0` sum to `1`. -/
theorem empGroupOne_add_empGroupZero (Y : ℕ → Ω → Fin 2) {n : ℕ} (hn : n ≠ 0) (ω : Ω) :
    empGroupOne Y n ω + empGroupZero Y n ω = 1 := by
  classical
  rw [empGroupOne_def, empGroupZero_def, ← mul_add, ← Finset.sum_add_distrib]
  have hterm (i : ℕ) :
      ({ω' | Y i ω' = 1} : Set Ω).indicator (1 : Ω → ℝ) ω +
        ({ω' | Y i ω' = 0} : Set Ω).indicator (1 : Ω → ℝ) ω = 1 := by
    match h : Y i ω with
    | 0 => simp [h]
    | 1 => simp [h]
  simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn)

/-- Summing `empJointOne X Y n ω a` over `a : α` recovers `empGroupOne Y n ω`. -/
theorem sum_empJointOne [Fintype α] (X : ℕ → Ω → α) (Y : ℕ → Ω → Fin 2)
    (n : ℕ) (ω : Ω) :
    ∑ a : α, empJointOne X Y n ω a = empGroupOne Y n ω := by
  classical
  simp_rw [empJointOne_def, empGroupOne_def, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h1 : Y i ω = 1
  · have hterm (a : α) :
        ({ω' | X i ω' = a ∧ Y i ω' = 1} : Set Ω).indicator (1 : Ω → ℝ) ω =
          if X i ω = a then 1 else 0 := by
      rw [Set.indicator_apply]
      simp [h1]
    simp [hterm, Set.indicator_of_mem, h1]
  · simp [h1]

/-- Summing `empJointZero X Y n ω a` over `a : α` recovers `empGroupZero Y n ω`. -/
theorem sum_empJointZero [Fintype α] (X : ℕ → Ω → α) (Y : ℕ → Ω → Fin 2)
    (n : ℕ) (ω : Ω) :
    ∑ a : α, empJointZero X Y n ω a = empGroupZero Y n ω := by
  classical
  simp_rw [empJointZero_def, empGroupZero_def, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h0 : Y i ω = 0
  · have hterm (a : α) :
        ({ω' | X i ω' = a ∧ Y i ω' = 0} : Set Ω).indicator (1 : Ω → ℝ) ω =
          if X i ω = a then 1 else 0 := by
      rw [Set.indicator_apply]
      simp [h0]
    simp [hterm, Set.indicator_of_mem, h0]
  · simp [h0]

/-- Whenever `0 < empGroupOne Y n ω`, the empirical conditional probabilities `empProbOne X Y n ω`
sum to `1`. -/
theorem sum_empProbOne [Fintype α] (X : ℕ → Ω → α) (Y : ℕ → Ω → Fin 2)
    {n : ℕ} {ω : Ω} (hpos : 0 < empGroupOne Y n ω) :
    ∑ a : α, empProbOne X Y n ω a = 1 := by
  simp_rw [empProbOne_eq_empJointOne_div, ← Finset.sum_div, sum_empJointOne, div_self hpos.ne']

/-- Whenever `0 < empGroupZero Y n ω`, the empirical conditional probabilities
`empProbZero X Y n ω` sum to `1`. -/
theorem sum_empProbZero [Fintype α] (X : ℕ → Ω → α) (Y : ℕ → Ω → Fin 2)
    {n : ℕ} {ω : Ω} (hpos : 0 < empGroupZero Y n ω) :
    ∑ a : α, empProbZero X Y n ω a = 1 := by
  simp_rw [empProbZero_eq_empJointZero_div, ← Finset.sum_div, sum_empJointZero, div_self hpos.ne']

section MeasurableEmpirical

variable [MeasurableSpace Ω]

/-- Measurability of `empGroupOne Y n`. -/
theorem measurable_empGroupOne {Y : ℕ → Ω → Fin 2} (hY : ∀ i, Measurable (Y i)) (n : ℕ) :
    Measurable (empGroupOne Y n) := by
  unfold empGroupOne
  refine measurable_const.mul (Finset.measurable_sum (Finset.range n) fun i _ ↦ ?_)
  exact measurable_const.indicator (hY i (measurableSet_singleton 1))

/-- Measurability of `empGroupZero Y n`. -/
theorem measurable_empGroupZero {Y : ℕ → Ω → Fin 2} (hY : ∀ i, Measurable (Y i)) (n : ℕ) :
    Measurable (empGroupZero Y n) := by
  unfold empGroupZero
  refine measurable_const.mul (Finset.measurable_sum (Finset.range n) fun i _ ↦ ?_)
  exact measurable_const.indicator (hY i (measurableSet_singleton 0))

/-- Measurability of `fun ω ↦ empJointOne X Y n ω a`. -/
theorem measurable_empJointOne [MeasurableSpace α] [MeasurableSingletonClass α]
    {X : ℕ → Ω → α} {Y : ℕ → Ω → Fin 2}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) (n : ℕ) (a : α) :
    Measurable (fun ω ↦ empJointOne X Y n ω a) := by
  unfold empJointOne
  refine measurable_const.mul (Finset.measurable_sum (Finset.range n) fun i _ ↦ ?_)
  have hset : {ω' | X i ω' = a ∧ Y i ω' = 1} = {ω' | X i ω' = a} ∩ {ω' | Y i ω' = 1} := rfl
  rw [hset]
  exact measurable_const.indicator
    ((hX i (measurableSet_singleton a)).inter (hY i (measurableSet_singleton 1)))

/-- Measurability of `fun ω ↦ empJointZero X Y n ω a`. -/
theorem measurable_empJointZero [MeasurableSpace α] [MeasurableSingletonClass α]
    {X : ℕ → Ω → α} {Y : ℕ → Ω → Fin 2}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) (n : ℕ) (a : α) :
    Measurable (fun ω ↦ empJointZero X Y n ω a) := by
  unfold empJointZero
  refine measurable_const.mul (Finset.measurable_sum (Finset.range n) fun i _ ↦ ?_)
  have hset : {ω' | X i ω' = a ∧ Y i ω' = 0} = {ω' | X i ω' = a} ∩ {ω' | Y i ω' = 0} := rfl
  rw [hset]
  exact measurable_const.indicator
    ((hX i (measurableSet_singleton a)).inter (hY i (measurableSet_singleton 0)))

/-- Measurability of `fun ω ↦ empProbOne X Y n ω a`. -/
theorem measurable_empProbOne [MeasurableSpace α] [MeasurableSingletonClass α]
    {X : ℕ → Ω → α} {Y : ℕ → Ω → Fin 2}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) (n : ℕ) (a : α) :
    Measurable (fun ω ↦ empProbOne X Y n ω a) := by
  simp_rw [empProbOne_eq_empJointOne_div]
  exact (measurable_empJointOne hX hY n a).div (measurable_empGroupOne hY n)

/-- Measurability of `fun ω ↦ empProbZero X Y n ω a`. -/
theorem measurable_empProbZero [MeasurableSpace α] [MeasurableSingletonClass α]
    {X : ℕ → Ω → α} {Y : ℕ → Ω → Fin 2}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) (n : ℕ) (a : α) :
    Measurable (fun ω ↦ empProbZero X Y n ω a) := by
  simp_rw [empProbZero_eq_empJointZero_div]
  exact (measurable_empJointZero hX hY n a).div (measurable_empGroupZero hY n)

/-- Measurability of the plug-in symmetric KL estimator `symKLEstimator X Y n`. -/
theorem measurable_symKLEstimator [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {X : ℕ → Ω → α} {Y : ℕ → Ω → Fin 2}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) (n : ℕ) :
    Measurable (symKLEstimator X Y n) := by
  unfold symKLEstimator symKLDivVec
  refine Finset.measurable_sum Finset.univ fun a _ ↦ ?_
  have hp := measurable_empProbOne hX hY n a
  have hq := measurable_empProbZero hX hY n a
  exact (hp.sub hq).mul (Real.measurable_log.comp (hp.div hq))

/-- Measurability of the estimation error `symKLError X Y P n`. -/
theorem measurable_symKLError [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {X : ℕ → Ω → α} {Y : ℕ → Ω → Fin 2}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) (P : Measure Ω) (n : ℕ) :
    Measurable (symKLError X Y P n) :=
  (measurable_symKLEstimator hX hY n).sub measurable_const

end MeasurableEmpirical

end EmpiricalTwoGroup

end Papers.arxiv_2401_16524
