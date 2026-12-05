module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mandala von Westenholz, Martin Atzmueller,
   Tim Römer, "Simplicial complexes in network intrusion profiling", arXiv:2408.09788,
   https://arxiv.org/abs/2408.09788. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# The Susceptible–Infectious (SI) Model and Synthetic Data Algorithm

Formalizes the continuous Susceptible–Infectious (SI) epidemic ODE model and the discrete
synthetic-data construction algorithm of Section 5.2 of `arXiv:2408.09788`
(`main.tex`, lines 1168–1264).

## Main declarations

- `Papers.arxiv_2408_09788.siRate`, `Papers.arxiv_2408_09788.avgVertexDegree`: the infection
  reproducing rate $r = P \cdot \lambda / N$ (`main.tex:1179`) and average vertex degree
  $\lambda$ of a finite simple graph.
- `Papers.arxiv_2408_09788.siInfected`, `Papers.arxiv_2408_09788.siSusceptible`: closed-form
  solutions for the infected count $g(t)$ (`\label{Eq: Infizierte zur Zeit t}`, `main.tex:1239`)
  and the repaired susceptible count $f(t) = N - g(t)$ (`\label{Eq: susceptibles zur Zeit t}`,
  `main.tex:1243`).
- `Papers.arxiv_2408_09788.siSusceptiblePaper`: the literal formula printed at
  `main.tex:1243`, used to witness its failure to satisfy $f(0) = N - g(0)$ and $f + g = N$ when
  $2 g(0) \neq N$.
- `Papers.arxiv_2408_09788.hasDerivAt_siInfected`,
  `Papers.arxiv_2408_09788.hasDerivAt_siSusceptible`,
  `Papers.arxiv_2408_09788.siInfected_eq_of_hasDerivAt`: verification of the SI logistic ODE
  system, partial-fraction identity, and IVP uniqueness.
- `Papers.arxiv_2408_09788.tendsto_siInfected_atTop`,
  `Papers.arxiv_2408_09788.tendsto_siSusceptible_atTop`: asymptotic limits $g(t) \to N$ and
  $f(t) \to 0$ as $t \to \infty$ (`main.tex:1247–1250`).
- `Papers.arxiv_2408_09788.siFrontier`, `Papers.arxiv_2408_09788.IsSIAlgStep`: formal
  specification of one discrete step of Algorithm 5.6 (`\label{Alg: construct data}`,
  `main.tex:1255–1264`), together with cardinality, support, existence, and congress-20 parameter
  results.

## Source correspondence

- `main.tex:1175–1180`: `siRate`, `avgVertexDegree`, `siInfected_add_siSusceptible_eq`.
- `main.tex:1187–1236`: `si_partial_fraction`, `hasDerivAt_siInfected`,
  `hasDerivAt_siInfected_mul_siSusceptible`, `hasDerivAt_siSusceptible`,
  `siInfected_eq_of_hasDerivAt`.
- `\label{Eq: Infizierte zur Zeit t}` (`main.tex:1239`): `siInfected`, `siInfected_zero`,
  `siInfected_pos`, `siInfected_lt`.
- `\label{Eq: susceptibles zur Zeit t}` (`main.tex:1243`): `siSusceptible`,
  `siSusceptible_zero`, `siSusceptible_pos`, `siSusceptible_lt`, `siSusceptiblePaper`.
- `main.tex:1245–1250`: `tendsto_siInfected_atTop`, `tendsto_siSusceptible_atTop`.
- `\label{Alg: construct data}` (`main.tex:1255–1264`, with `main.tex:1157`): `siFrontier`,
  `IsSIAlgStep`, `IsSIAlgStep.card_eq`, `IsSIAlgStep.subset_union`, `exists_isSIAlgStep_of_le`,
  `congressPopulation`, `congressStartSize`, `congressContactProb`.

## Formalization Notes

- In `\label{Eq: susceptibles zur Zeit t}` (`main.tex:1243`), the formula for $f(t)$ is printed
  as $N / (1 + (N / g(0) - 1) e^{rt})$ (`siSusceptiblePaper`), reusing the infected coefficient
  $(N / g(0) - 1) = (N - g(0)) / g(0)$ instead of its reciprocal $g(0) / (N - g(0)) =
  N / f(0) - 1$. At $t = 0$ this evaluates to $g(0)$ rather than $N - g(0)$, violating
  $f(t) + g(t) = N$ whenever $2 g(0) \neq N$ (witnessed by `siSusceptiblePaper_zero` and
  `siSusceptiblePaper_counterexample` for $N = 20, g(0) = 4$). The repaired formula
  `siSusceptible` uses $g(0) / (N - g(0))$.
-/

public section

namespace Papers.arxiv_2408_09788

section ContinuousSIModel

open Filter
open scoped Topology

/-- The SI infection reproducing rate `r = P * avgDeg / N` (`main.tex:1179`), where `P` is the
transmission probability per contact, `avgDeg` is the average contact number, and `N` is the
population size. -/
noncomputable def siRate (P avgDeg N : ℝ) : ℝ :=
  P * avgDeg / N

/-- Definitional equation for `siRate`. -/
theorem siRate_def (P avgDeg N : ℝ) :
    siRate P avgDeg N = P * avgDeg / N := by rfl

/-- Nonnegativity of `siRate` for nonnegative parameters. -/
theorem siRate_nonneg {P avgDeg N : ℝ} (hP : 0 ≤ P) (hdeg : 0 ≤ avgDeg) (hN : 0 ≤ N) :
    0 ≤ siRate P avgDeg N := by
  rw [siRate_def]
  exact div_nonneg (mul_nonneg hP hdeg) hN

/-- Positivity of `siRate` for strictly positive parameters. -/
theorem siRate_pos {P avgDeg N : ℝ} (hP : 0 < P) (hdeg : 0 < avgDeg) (hN : 0 < N) :
    0 < siRate P avgDeg N := by
  rw [siRate_def]
  exact div_pos (mul_pos hP hdeg) hN

/-- Average vertex degree (the average `(1, 1)`-degree `λ` in `main.tex:1179`) of a finite simple
graph `G`. -/
noncomputable def avgVertexDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  (∑ v : V, (G.degree v : ℝ)) / Fintype.card V

/-- Definitional equation for `avgVertexDegree`. -/
theorem avgVertexDegree_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    avgVertexDegree G = (∑ v : V, (G.degree v : ℝ)) / Fintype.card V := by rfl

/-- By the handshaking lemma, `avgVertexDegree G` equals `2 * |E(G)| / |V(G)|`. -/
theorem avgVertexDegree_eq_two_mul_card_edgeFinset_div {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    avgVertexDegree G = 2 * (G.edgeFinset.card : ℝ) / Fintype.card V := by
  rw [avgVertexDegree_def]
  have hsum : (∑ v : V, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [hsum]

/-- Closed-form number of infectious individuals `g(t)` in the SI model
(`\label{Eq: Infizierte zur Zeit t}`, `main.tex:1239`). -/
noncomputable def siInfected (N g₀ r t : ℝ) : ℝ :=
  N / (1 + (N / g₀ - 1) * Real.exp (-r * t))

/-- Definitional equation for `siInfected`. -/
theorem siInfected_def (N g₀ r t : ℝ) :
    siInfected N g₀ r t = N / (1 + (N / g₀ - 1) * Real.exp (-r * t)) := by rfl

/-- Repaired closed-form number of susceptible individuals `f(t) = N - g(t)` in the SI model
(`\label{Eq: susceptibles zur Zeit t}`, `main.tex:1243`, replacing `(N / g₀ - 1)` by
`g₀ / (N - g₀)`). -/
noncomputable def siSusceptible (N g₀ r t : ℝ) : ℝ :=
  N / (1 + (g₀ / (N - g₀)) * Real.exp (r * t))

/-- Definitional equation for `siSusceptible`. -/
theorem siSusceptible_def (N g₀ r t : ℝ) :
    siSusceptible N g₀ r t = N / (1 + (g₀ / (N - g₀)) * Real.exp (r * t)) := by rfl

/-- The literal formula printed at `\label{Eq: susceptibles zur Zeit t}` (`main.tex:1243`),
recorded for comparison and counterexamples. -/
noncomputable def siSusceptiblePaper (N g₀ r t : ℝ) : ℝ :=
  N / (1 + (N / g₀ - 1) * Real.exp (r * t))

/-- Definitional equation for `siSusceptiblePaper`. -/
theorem siSusceptiblePaper_def (N g₀ r t : ℝ) :
    siSusceptiblePaper N g₀ r t = N / (1 + (N / g₀ - 1) * Real.exp (r * t)) := by rfl

/-- At `t = 0`, `siInfected N g₀ r 0 = g₀` whenever `N ≠ 0` and `g₀ ≠ 0`. -/
@[simp] theorem siInfected_zero {N g₀ r : ℝ} (hN : N ≠ 0) (hg₀ : g₀ ≠ 0) :
    siInfected N g₀ r 0 = g₀ := by
  have h1 : 1 + (N / g₀ - 1) * Real.exp (-r * 0) = N / g₀ := by
    simp only [mul_zero, Real.exp_zero, mul_one]
    ring
  rw [siInfected_def, h1, div_eq_iff (div_ne_zero hN hg₀)]
  field_simp [hg₀]

/-- At `t = 0`, `siSusceptible N g₀ r 0 = N - g₀` whenever `N ≠ 0` and `g₀ ≠ N`. -/
@[simp] theorem siSusceptible_zero {N g₀ r : ℝ} (hN : N ≠ 0) (hg₀ : g₀ ≠ N) :
    siSusceptible N g₀ r 0 = N - g₀ := by
  have hsub : N - g₀ ≠ 0 := sub_ne_zero.mpr hg₀.symm
  have h1 : 1 + g₀ / (N - g₀) * Real.exp (r * 0) = N / (N - g₀) := by
    simp only [mul_zero, Real.exp_zero, mul_one]
    field_simp [hsub]
    ring
  rw [siSusceptible_def, h1, div_div_eq_mul_div, mul_div_cancel_left₀ _ hN]

/-- The paper's literal formula `siSusceptiblePaper` evaluates to `g₀` at `t = 0` when `N ≠ 0`
and `g₀ ≠ 0`. -/
@[simp] theorem siSusceptiblePaper_zero {N g₀ r : ℝ} (hN : N ≠ 0) (hg₀ : g₀ ≠ 0) :
    siSusceptiblePaper N g₀ r 0 = g₀ := by
  have h1 : 1 + (N / g₀ - 1) * Real.exp (r * 0) = N / g₀ := by
    simp only [mul_zero, Real.exp_zero, mul_one]
    ring
  rw [siSusceptiblePaper_def, h1, div_eq_iff (div_ne_zero hN hg₀)]
  field_simp [hg₀]

/-- Consequently, `siSusceptiblePaper N g₀ r 0 ≠ N - g₀` whenever `N ≠ 0`, `g₀ ≠ 0`, and
`2 * g₀ ≠ N`. -/
theorem siSusceptiblePaper_zero_ne_sub {N g₀ r : ℝ} (hN : N ≠ 0) (hg₀ : g₀ ≠ 0)
    (hne : 2 * g₀ ≠ N) : siSusceptiblePaper N g₀ r 0 ≠ N - g₀ := by
  rw [siSusceptiblePaper_zero hN hg₀]
  intro h
  apply hne
  linarith

/-- Explicit counterexample at the congress-20 parameters `N = 20`, `g₀ = 4` showing that
`siSusceptiblePaper` fails both `f(0) = N - g(0)` and `f(t) + g(t) = N`. -/
theorem siSusceptiblePaper_counterexample :
    siSusceptiblePaper 20 4 1 0 = 4 ∧
      siSusceptible 20 4 1 0 = 16 ∧
      siInfected 20 4 1 0 + siSusceptiblePaper 20 4 1 0 = 8 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [siSusceptiblePaper_zero (by norm_num) (by norm_num)]
  · rw [siSusceptible_zero (by norm_num) (by norm_num)]
    norm_num
  · rw [siInfected_zero (by norm_num) (by norm_num),
      siSusceptiblePaper_zero (by norm_num) (by norm_num)]
    norm_num

private lemma siInfected_denom_pos {N g₀ : ℝ} (hg₀ : 0 < g₀) (hN : g₀ ≤ N) (r t : ℝ) :
    0 < 1 + (N / g₀ - 1) * Real.exp (-r * t) := by
  have h1 : 0 ≤ N / g₀ - 1 := sub_nonneg.mpr ((one_le_div hg₀).mpr hN)
  have h2 : 0 ≤ (N / g₀ - 1) * Real.exp (-r * t) := mul_nonneg h1 (Real.exp_pos _).le
  linarith

private lemma siSusceptible_denom_pos {N g₀ : ℝ} (hg₀ : 0 < g₀) (hN : g₀ < N) (r t : ℝ) :
    0 < 1 + (g₀ / (N - g₀)) * Real.exp (r * t) := by
  have h1 : 0 < g₀ / (N - g₀) := div_pos hg₀ (sub_pos.mpr hN)
  have h2 : 0 < (g₀ / (N - g₀)) * Real.exp (r * t) := mul_pos h1 (Real.exp_pos _)
  linarith

/-- Conservation of total population (`\label{Eq: constant individuals}`, `main.tex:1177`):
`siInfected N g₀ r t + siSusceptible N g₀ r t = N` for `0 < g₀ < N`. -/
theorem siInfected_add_siSusceptible_eq {N g₀ : ℝ} (hg₀ : 0 < g₀) (hN : g₀ < N) (r t : ℝ) :
    siInfected N g₀ r t + siSusceptible N g₀ r t = N := by
  have hdi : 1 + (N / g₀ - 1) * Real.exp (-r * t) ≠ 0 :=
    (siInfected_denom_pos hg₀ hN.le r t).ne'
  have hds : 1 + (g₀ / (N - g₀)) * Real.exp (r * t) ≠ 0 :=
    (siSusceptible_denom_pos hg₀ hN r t).ne'
  have hg0 : g₀ ≠ 0 := hg₀.ne'
  have hsub : N - g₀ ≠ 0 := (sub_pos.mpr hN).ne'
  have hexp : Real.exp (r * t) ≠ 0 := (Real.exp_pos _).ne'
  rw [siInfected_def, siSusceptible_def, neg_mul, Real.exp_neg]
  field_simp [hdi, hds, hg0, hsub, hexp]
  ring

/-- Susceptible count expressed as `N - siInfected N g₀ r t` for `0 < g₀ < N`. -/
theorem siSusceptible_eq_sub_siInfected {N g₀ : ℝ} (hg₀ : 0 < g₀) (hN : g₀ < N) (r t : ℝ) :
    siSusceptible N g₀ r t = N - siInfected N g₀ r t := by
  linarith [siInfected_add_siSusceptible_eq hg₀ hN r t]

/-- Positivity of `siInfected` for `0 < g₀ ≤ N`. -/
theorem siInfected_pos_of_le {N g₀ : ℝ} (hg₀ : 0 < g₀) (hN : g₀ ≤ N) (r t : ℝ) :
    0 < siInfected N g₀ r t := by
  rw [siInfected_def]
  exact div_pos (hg₀.trans_le hN) (siInfected_denom_pos hg₀ hN r t)

/-- Positivity of `siInfected` for `0 < g₀ < N`. -/
theorem siInfected_pos {N g₀ : ℝ} (hg₀ : 0 < g₀) (hN : g₀ < N) (r t : ℝ) :
    0 < siInfected N g₀ r t :=
  siInfected_pos_of_le hg₀ hN.le r t

/-- Upper bound `siInfected N g₀ r t ≤ N` for `0 < g₀ ≤ N`. -/
theorem siInfected_le {N g₀ : ℝ} (hg₀ : 0 < g₀) (hN : g₀ ≤ N) (r t : ℝ) :
    siInfected N g₀ r t ≤ N := by
  rw [siInfected_def]
  have hden_ge : 1 ≤ 1 + (N / g₀ - 1) * Real.exp (-r * t) := by
    have h1 : 0 ≤ N / g₀ - 1 := sub_nonneg.mpr ((one_le_div hg₀).mpr hN)
    linarith [mul_nonneg h1 (Real.exp_pos (-r * t)).le]
  exact div_le_self (hg₀.trans_le hN).le hden_ge

/-- Strict upper bound `siInfected N g₀ r t < N` for `0 < g₀ < N`. -/
theorem siInfected_lt {N g₀ : ℝ} (hg₀ : 0 < g₀) (hN : g₀ < N) (r t : ℝ) :
    siInfected N g₀ r t < N := by
  rw [siInfected_def]
  have hden_gt : 1 < 1 + (N / g₀ - 1) * Real.exp (-r * t) := by
    have h1 : 0 < N / g₀ - 1 := sub_pos.mpr ((one_lt_div hg₀).mpr hN)
    linarith [mul_pos h1 (Real.exp_pos (-r * t))]
  exact div_lt_self (hg₀.trans hN) hden_gt

/-- Positivity of `siSusceptible` for `0 < g₀ < N`. -/
theorem siSusceptible_pos {N g₀ : ℝ} (hg₀ : 0 < g₀) (hN : g₀ < N) (r t : ℝ) :
    0 < siSusceptible N g₀ r t := by
  rw [siSusceptible_def]
  exact div_pos (hg₀.trans hN) (siSusceptible_denom_pos hg₀ hN r t)

/-- Strict upper bound `siSusceptible N g₀ r t < N` for `0 < g₀ < N`. -/
theorem siSusceptible_lt {N g₀ : ℝ} (hg₀ : 0 < g₀) (hN : g₀ < N) (r t : ℝ) :
    siSusceptible N g₀ r t < N := by
  rw [siSusceptible_eq_sub_siInfected hg₀ hN r t]
  linarith [siInfected_pos hg₀ hN r t]

/-- Partial-fraction decomposition (`main.tex:1209–1213`):
`1 / (V * (1 - V / N)) = 1 / V + (1 / N) / (1 - V / N)` whenever `N ≠ 0`, `V ≠ 0`, `V ≠ N`. -/
theorem si_partial_fraction {N V : ℝ} (hN : N ≠ 0) (hV0 : V ≠ 0) (hVN : V ≠ N) :
    1 / (V * (1 - V / N)) = 1 / V + (1 / N) / (1 - V / N) := by
  have h1 : 1 - V / N ≠ 0 := by
    intro h
    apply hVN
    have h' : V / N = 1 := by linarith
    exact (div_eq_one_iff_eq hN).mp h'
  field_simp [hN, hV0, h1]
  ring

/-- `siInfected N g₀ r` solves the logistic SI differential equation (`\label{Eq:
Differentialgleichung}`, `main.tex:1201`) `dV/dt = r * V * (1 - V / N)` for `0 < g₀ ≤ N`. -/
theorem hasDerivAt_siInfected {N g₀ : ℝ} (hg₀ : 0 < g₀) (hN : g₀ ≤ N) (r t : ℝ) :
    HasDerivAt (siInfected N g₀ r)
      (r * siInfected N g₀ r t * (1 - siInfected N g₀ r t / N)) t := by
  have hden_ne : 1 + (N / g₀ - 1) * Real.exp (-r * t) ≠ 0 :=
    (siInfected_denom_pos hg₀ hN r t).ne'
  have hN_ne : N ≠ 0 := (hg₀.trans_le hN).ne'
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-r * s)) (Real.exp (-r * t) * (-r)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -r * s) (-r) t := by
      simpa using (hasDerivAt_id t).const_mul (-r)
    exact hlin.exp
  have hden : HasDerivAt (fun s : ℝ ↦ 1 + (N / g₀ - 1) * Real.exp (-r * s))
      ((N / g₀ - 1) * (Real.exp (-r * t) * (-r))) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hexp.const_mul (N / g₀ - 1))
  have hquot : HasDerivAt (fun s : ℝ ↦ N / (1 + (N / g₀ - 1) * Real.exp (-r * s)))
      ((0 * (1 + (N / g₀ - 1) * Real.exp (-r * t)) -
        N * ((N / g₀ - 1) * (Real.exp (-r * t) * (-r)))) /
        (1 + (N / g₀ - 1) * Real.exp (-r * t)) ^ 2) t :=
    (hasDerivAt_const t N).fun_div hden hden_ne
  have hfun : (fun s : ℝ ↦ N / (1 + (N / g₀ - 1) * Real.exp (-r * s))) = siInfected N g₀ r :=
    funext fun s ↦ (siInfected_def N g₀ r s).symm
  rw [hfun] at hquot
  convert hquot using 1
  rw [siInfected_def]
  field_simp [hN_ne, hden_ne]
  ring

/-- Coupled product form of the SI infection derivative (`main.tex:1189, 1199`):
`dV/dt = (r / N) * siInfected * siSusceptible` for `0 < g₀ < N`. -/
theorem hasDerivAt_siInfected_mul_siSusceptible {N g₀ : ℝ} (hg₀ : 0 < g₀) (hN : g₀ < N)
    (r t : ℝ) :
    HasDerivAt (siInfected N g₀ r)
      ((r / N) * siInfected N g₀ r t * siSusceptible N g₀ r t) t := by
  have hN_ne : N ≠ 0 := (hg₀.trans hN).ne'
  convert hasDerivAt_siInfected hg₀ hN.le r t using 1
  rw [siSusceptible_eq_sub_siInfected hg₀ hN r t]
  field_simp [hN_ne]

/-- Coupled product form of the SI susceptible derivative (`main.tex:1188, 1199`):
`dS/dt = -(r / N) * siInfected * siSusceptible` for `0 < g₀ < N`. -/
theorem hasDerivAt_siSusceptible {N g₀ : ℝ} (hg₀ : 0 < g₀) (hN : g₀ < N) (r t : ℝ) :
    HasDerivAt (siSusceptible N g₀ r)
      (-(r / N) * siInfected N g₀ r t * siSusceptible N g₀ r t) t := by
  have hsub := (hasDerivAt_const t N).fun_sub (hasDerivAt_siInfected_mul_siSusceptible hg₀ hN r t)
  have hfun : (fun s : ℝ ↦ N - siInfected N g₀ r s) = siSusceptible N g₀ r :=
    funext fun s ↦ (siSusceptible_eq_sub_siInfected hg₀ hN r s).symm
  rw [hfun] at hsub
  convert hsub using 1
  ring

/-- Algebraic equivalence between the coupled SI rate `c * V * S` and the logistic form
`r * V * (1 - V / N)` under `S + V = N` and `r = c * N` (`main.tex:1189–1201`). -/
theorem siODE_rhs_eq_logistic {N c r V S : ℝ} (hN : N ≠ 0) (hr : r = c * N) (hsum : S + V = N) :
    c * V * S = r * V * (1 - V / N) := by
  have hS : S = N - V := eq_sub_of_add_eq hsum
  rw [hr, hS]
  field_simp [hN]

/-- Uniqueness for the logistic SI IVP (`\label{Eq: Differentialgleichung}`, `main.tex:1201,
1239`): any global nonvanishing solution
`V` to `dV/dt = r * V * (1 - V / N)` agrees with `siInfected N (V 0) r`. -/
theorem siInfected_eq_of_hasDerivAt {N r : ℝ} (hN : N ≠ 0) {V : ℝ → ℝ} (hV0 : ∀ t, V t ≠ 0)
    (hderiv : ∀ t, HasDerivAt V (r * V t * (1 - V t / N)) t) :
    ∀ t, V t = siInfected N (V 0) r t := by
  let W : ℝ → ℝ := fun t ↦ (N / V t - 1) * Real.exp (r * t)
  have hW_deriv : ∀ t, HasDerivAt W 0 t := by
    intro t
    have hinv : HasDerivAt (fun s ↦ (V s)⁻¹)
        (-(r * V t * (1 - V t / N)) / (V t) ^ 2) t := (hderiv t).fun_inv (hV0 t)
    have hleft : HasDerivAt (fun s ↦ N / V s - 1)
        (N * (-(r * V t * (1 - V t / N)) / (V t) ^ 2) - 0) t := by
      simpa [div_eq_mul_inv] using (hinv.const_mul N).fun_sub (hasDerivAt_const t (1 : ℝ))
    have hexp : HasDerivAt (fun s ↦ Real.exp (r * s)) (Real.exp (r * t) * r) t := by
      have hlin : HasDerivAt (fun s ↦ r * s) r t := by
        simpa using (hasDerivAt_id t).const_mul r
      exact hlin.exp
    have hmul := hleft.fun_mul hexp
    convert hmul using 1
    field_simp [hN, hV0 t]
    ring
  have hW_const : ∀ t, W t = W 0 := fun t ↦ is_const_of_deriv_eq_zero
    (fun s ↦ (hW_deriv s).differentiableAt) (fun s ↦ (hW_deriv s).deriv) t 0
  intro t
  have hWt : (N / V t - 1) * Real.exp (r * t) = N / V 0 - 1 := by
    have := hW_const t
    simpa [W] using this
  have hN_div : N / V t = 1 + (N / V 0 - 1) * Real.exp (-r * t) := by
    have hmul := congrArg (· * Real.exp (-r * t)) hWt
    have hexp_mul : Real.exp (r * t) * Real.exp (-r * t) = 1 := by
      rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
    calc N / V t = (N / V t - 1) * (Real.exp (r * t) * Real.exp (-r * t)) + 1 := by
            rw [hexp_mul, mul_one]; ring
      _ = ((N / V t - 1) * Real.exp (r * t)) * Real.exp (-r * t) + 1 := by ring
      _ = (N / V 0 - 1) * Real.exp (-r * t) + 1 := by rw [hmul]
      _ = 1 + (N / V 0 - 1) * Real.exp (-r * t) := by ring
  have hden_ne : 1 + (N / V 0 - 1) * Real.exp (-r * t) ≠ 0 := by
    rw [← hN_div]
    exact div_ne_zero hN (hV0 t)
  rw [siInfected_def, ← hN_div]
  field_simp [hN, hV0 t]

/-- Uniqueness for the susceptible compartment `S = N - V` in the SI IVP. -/
theorem siSusceptible_eq_of_hasDerivAt {N r : ℝ} (hN : N ≠ 0) {V S : ℝ → ℝ}
    (hV0 : ∀ t, V t ≠ 0) (hV0_ne : V 0 ≠ N) (hsum : ∀ t, S t + V t = N)
    (hderiv : ∀ t, HasDerivAt V (r * V t * (1 - V t / N)) t) :
    ∀ t, S t = siSusceptible N (V 0) r t := by
  have hV_eq := siInfected_eq_of_hasDerivAt hN hV0 hderiv
  intro t
  have hSt : S t = N - siInfected N (V 0) r t := by
    linarith [hsum t, hV_eq t]
  rw [hSt, siInfected_def, siSusceptible_def]
  have hdi : 1 + (N / V 0 - 1) * Real.exp (-r * t) ≠ 0 := by
    have hVt := hV_eq t
    rw [siInfected_def] at hVt
    intro hzero
    apply hV0 t
    rw [hVt, hzero, div_zero]
  have hsub : N - V 0 ≠ 0 := sub_ne_zero.mpr hV0_ne.symm
  have hexp : Real.exp (r * t) ≠ 0 := (Real.exp_pos _).ne'
  have hsum_ne : N - V 0 + V 0 * Real.exp (r * t) ≠ 0 := by
    intro hzero
    apply hdi
    rw [neg_mul, Real.exp_neg]
    field_simp [hV0 0, hexp]
    linarith
  have hden1 : 1 + (N / V 0 - 1) * Real.exp (-r * t) =
      (N - V 0 + V 0 * Real.exp (r * t)) / (V 0 * Real.exp (r * t)) := by
    rw [neg_mul, Real.exp_neg]
    field_simp [hV0 0, hexp]
    ring
  have hden2 : 1 + (V 0 / (N - V 0)) * Real.exp (r * t) =
      (N - V 0 + V 0 * Real.exp (r * t)) / (N - V 0) := by
    field_simp [hsub]
  rw [hden1, hden2]
  field_simp [hsum_ne, hV0 0, hexp, hsub]
  ring

/-- Asymptotic limit of the infected population (`main.tex:1247`): `siInfected N g₀ r t → N`
as `t → ∞` when `0 < r` and `0 < g₀ ≤ N`. -/
theorem tendsto_siInfected_atTop {N g₀ r : ℝ} (hr : 0 < r) (hg₀ : 0 < g₀) (hN : g₀ ≤ N) :
    Tendsto (siInfected N g₀ r) atTop (𝓝 N) := by
  have hlin : Tendsto (fun t : ℝ ↦ -r * t) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hr)
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-r * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlin
  have hlow : Tendsto (fun t : ℝ ↦ N - N * (N / g₀ - 1) * Real.exp (-r * t)) atTop (𝓝 N) := by
    have hmul := hexp.const_mul (N * (N / g₀ - 1))
    simpa [mul_assoc] using (tendsto_const_nhds (x := N)).sub hmul
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds ?_ ?_
  · intro t
    have hD : 0 < 1 + (N / g₀ - 1) * Real.exp (-r * t) := siInfected_denom_pos hg₀ hN r t
    rw [siInfected_def, le_div_iff₀ hD]
    have hN0 : 0 ≤ N := hg₀.le.trans hN
    nlinarith [sq_nonneg ((N / g₀ - 1) * Real.exp (-r * t))]
  · intro t
    exact siInfected_le hg₀ hN r t

/-- Asymptotic limit of the susceptible population (`main.tex:1248`):
`siSusceptible N g₀ r t → 0` as `t → ∞` when `0 < r` and `0 < g₀ < N`. -/
theorem tendsto_siSusceptible_atTop {N g₀ r : ℝ} (hr : 0 < r) (hg₀ : 0 < g₀) (hN : g₀ < N) :
    Tendsto (siSusceptible N g₀ r) atTop (𝓝 0) := by
  have hfun : siSusceptible N g₀ r = fun t ↦ N - siInfected N g₀ r t :=
    funext fun t ↦ siSusceptible_eq_sub_siInfected hg₀ hN r t
  rw [hfun]
  simpa using (tendsto_const_nhds (x := N)).sub (tendsto_siInfected_atTop hr hg₀ hN.le)

end ContinuousSIModel

section DiscreteAlgorithm

variable {V : Type*}

/-- The susceptible frontier of an initial infectious vertex set `I₀` in a finite simple graph
`G` (`\label{Alg: construct data}` Step 3, `main.tex:1260`): all vertices `v ∉ I₀` adjacent in
`G` to at least one vertex `u ∈ I₀`. -/
def siFrontier [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (I₀ : Finset V) : Finset V :=
  Finset.univ.filter fun v ↦ v ∉ I₀ ∧ ∃ u ∈ I₀, G.Adj u v

/-- Definitional equation for `siFrontier`. -/
theorem siFrontier_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (I₀ : Finset V) :
    siFrontier G I₀ = Finset.univ.filter fun v ↦ v ∉ I₀ ∧ ∃ u ∈ I₀, G.Adj u v := by rfl

/-- Membership characterization for `siFrontier`. -/
@[simp, grind =] theorem mem_siFrontier_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {I₀ : Finset V} {v : V} :
    v ∈ siFrontier G I₀ ↔ v ∉ I₀ ∧ ∃ u ∈ I₀, G.Adj u v := by
  rw [siFrontier_def, Finset.mem_filter]
  simp

/-- The susceptible frontier `siFrontier G I₀` is disjoint from `I₀`. -/
theorem disjoint_siFrontier [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (I₀ : Finset V) : Disjoint I₀ (siFrontier G I₀) := by
  rw [Finset.disjoint_left]
  intro v hv hvF
  exact (mem_siFrontier_iff.mp hvF).1 hv

/-- `siFrontier G I₀` expressed as `(⋃ u ∈ I₀, G.neighborFinset u) \ I₀`. -/
theorem siFrontier_eq_biUnion_sdiff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (I₀ : Finset V) :
    siFrontier G I₀ = (I₀.biUnion fun u ↦ G.neighborFinset u) \ I₀ := by
  ext v
  simp only [mem_siFrontier_iff, Finset.mem_sdiff, Finset.mem_biUnion,
    SimpleGraph.mem_neighborFinset]
  tauto

/-- Upper bound on the frontier size in terms of the remaining susceptible vertices. -/
theorem siFrontier_card_le [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (I₀ : Finset V) :
    (siFrontier G I₀).card ≤ Fintype.card V - I₀.card := by
  have hsub : siFrontier G I₀ ⊆ Finset.univ \ I₀ := by
    intro v hv
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, (mem_siFrontier_iff.mp hv).1⟩
  have hle := Finset.card_le_card hsub
  rwa [Finset.card_sdiff_of_subset (Finset.subset_univ I₀), Finset.card_univ] at hle

/-- Specification of one discrete step of the SI synthetic-data algorithm
(`\label{Alg: construct data}`, `main.tex:1255–1264`): `I₁` extends `I₀` by adding `k` newly
infected vertices drawn from the susceptible frontier `siFrontier G I₀`. -/
def IsSIAlgStep [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (I₀ I₁ : Finset V) (k : ℕ) : Prop :=
  I₀ ⊆ I₁ ∧ I₁ \ I₀ ⊆ siFrontier G I₀ ∧ (I₁ \ I₀).card = k

/-- Definitional characterization of `IsSIAlgStep`. -/
theorem isSIAlgStep_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (I₀ I₁ : Finset V) (k : ℕ) :
    IsSIAlgStep G I₀ I₁ k = (I₀ ⊆ I₁ ∧ I₁ \ I₀ ⊆ siFrontier G I₀ ∧ (I₁ \ I₀).card = k) := by
  rfl

/-- Characterization of `IsSIAlgStep`. -/
@[simp, grind =] theorem isSIAlgStep_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {I₀ I₁ : Finset V} {k : ℕ} :
    IsSIAlgStep G I₀ I₁ k ↔ I₀ ⊆ I₁ ∧ I₁ \ I₀ ⊆ siFrontier G I₀ ∧ (I₁ \ I₀).card = k := by
  rfl

/-- After one discrete SI step, `I₁.card = I₀.card + k`. -/
theorem IsSIAlgStep.card_eq [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {I₀ I₁ : Finset V} {k : ℕ} (h : IsSIAlgStep G I₀ I₁ k) :
    I₁.card = I₀.card + k := by
  have hs := Finset.card_sdiff_add_card_eq_card h.1
  rw [h.2.2] at hs
  omega

/-- Every vertex in `I₁` lies in `I₀ ∪ siFrontier G I₀`. -/
theorem IsSIAlgStep.subset_union [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {I₀ I₁ : Finset V} {k : ℕ} (h : IsSIAlgStep G I₀ I₁ k) :
    I₁ ⊆ I₀ ∪ siFrontier G I₀ := by
  intro v hv
  by_cases hv0 : v ∈ I₀
  · exact Finset.mem_union_left _ hv0
  · exact Finset.mem_union_right _ (h.2.1 (Finset.mem_sdiff.mpr ⟨hv, hv0⟩))

/-- The number of newly infected vertices `k` is bounded by `(siFrontier G I₀).card`. -/
theorem IsSIAlgStep.card_le_frontier [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {I₀ I₁ : Finset V} {k : ℕ} (h : IsSIAlgStep G I₀ I₁ k) :
    k ≤ (siFrontier G I₀).card :=
  h.2.2 ▸ Finset.card_le_card h.2.1

/-- Equivalence between `IsSIAlgStep G I₀ I₁ k` and choosing a `k`-element subset `ΔI` of
`siFrontier G I₀` and forming `I₁ = I₀ ∪ ΔI`. -/
theorem isSIAlgStep_iff_exists_subset_frontier [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {I₀ I₁ : Finset V} {k : ℕ} :
    IsSIAlgStep G I₀ I₁ k ↔
      ∃ ΔI ⊆ siFrontier G I₀, ΔI.card = k ∧ I₁ = I₀ ∪ ΔI := by
  constructor
  · intro h
    refine ⟨I₁ \ I₀, h.2.1, h.2.2, ?_⟩
    exact (Finset.union_sdiff_of_subset h.1).symm
  · rintro ⟨ΔI, hsub, hcard, rfl⟩
    have hdis : Disjoint I₀ ΔI := (disjoint_siFrontier G I₀).mono_right hsub
    refine ⟨Finset.subset_union_left, ?_, ?_⟩
    · rw [Finset.union_sdiff_cancel_left hdis]
      exact hsub
    · rw [Finset.union_sdiff_cancel_left hdis]
      exact hcard

/-- Whenever `k ≤ (siFrontier G I₀).card`, there exists a valid next infectious set `I₁`
satisfying `IsSIAlgStep G I₀ I₁ k`. -/
theorem exists_isSIAlgStep_of_le [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (I₀ : Finset V) {k : ℕ} (hk : k ≤ (siFrontier G I₀).card) :
    ∃ I₁ : Finset V, IsSIAlgStep G I₀ I₁ k := by
  obtain ⟨ΔI, hsub, hcard⟩ := Finset.exists_subset_card_eq hk
  exact ⟨I₀ ∪ ΔI, isSIAlgStep_iff_exists_subset_frontier.mpr ⟨ΔI, hsub, hcard, rfl⟩⟩

/-- Number of individuals in the reduced congress network (`main.tex:1157`). -/
def congressPopulation : ℕ := 20

/-- Definitional equation for `congressPopulation`. -/
theorem congressPopulation_def : congressPopulation = 20 := by rfl

/-- Initial attacker sample size `k = g(0) = 4` (`\label{Alg: construct data}`, `main.tex:1258`). -/
def congressStartSize : ℕ := 4

/-- Definitional equation for `congressStartSize`. -/
theorem congressStartSize_def : congressStartSize = 4 := by rfl

/-- Contact infection probability `P = 0.2 = 1 / 5` (`\label{Alg: construct data}`,
`main.tex:1259`). -/
noncomputable def congressContactProb : ℝ := (1 : ℝ) / 5

/-- Definitional equation for `congressContactProb`. -/
theorem congressContactProb_def : congressContactProb = (1 : ℝ) / 5 := by rfl

/-- `0 < congressContactProb`. -/
theorem congressContactProb_pos : 0 < congressContactProb := by
  rw [congressContactProb_def]
  norm_num

/-- `congressContactProb < 1`. -/
theorem congressContactProb_lt_one : congressContactProb < 1 := by
  rw [congressContactProb_def]
  norm_num

/-- Initial infected count at `t = 0` for the congress-20 parameterization. -/
theorem siInfected_congress_zero (r : ℝ) :
    siInfected congressPopulation congressStartSize r 0 = congressStartSize := by
  rw [congressPopulation_def, congressStartSize_def]
  exact siInfected_zero (by norm_num) (by norm_num)

/-- Initial susceptible count at `t = 0` for the congress-20 parameterization. -/
theorem siSusceptible_congress_zero (r : ℝ) :
    siSusceptible congressPopulation congressStartSize r 0 = 16 := by
  rw [congressPopulation_def, congressStartSize_def,
    siSusceptible_zero (by norm_num) (by norm_num)]
  norm_num

/-- Non-vacuity witness for `IsSIAlgStep` on a `20`-vertex graph (`Fin 20`, matching
`congressPopulation = 20`) with initial attacker set of size `congressStartSize = 4`. -/
theorem exists_isSIAlgStep_congress_complete {k : ℕ} (hk : k ≤ 16) :
    ∃ I₁ : Finset (Fin 20),
      IsSIAlgStep (⊤ : SimpleGraph (Fin 20)) {0, 1, 2, 3} I₁ k := by
  have hcard : ({0, 1, 2, 3} : Finset (Fin 20)).card = 4 := by decide
  have hsub : Finset.univ \ ({0, 1, 2, 3} : Finset (Fin 20)) ⊆
      siFrontier (⊤ : SimpleGraph (Fin 20)) {0, 1, 2, 3} := by
    intro v hv
    rw [Finset.mem_sdiff] at hv
    refine mem_siFrontier_iff.mpr ⟨hv.2, 0, by decide, ?_⟩
    exact fun h ↦ hv.2 (h ▸ by decide)
  have hle : 16 ≤ (siFrontier (⊤ : SimpleGraph (Fin 20)) {0, 1, 2, 3}).card := by
    have hs := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hcard] at hs
    exact hs
  exact exists_isSIAlgStep_of_le _ _ (hk.trans hle)

end DiscreteAlgorithm

end Papers.arxiv_2408_09788
