module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holden Lee, Matheau Santana-Gijzen,
   "Convergence Bounds for Sequential Monte Carlo on Multimodal Distributions using Soft
   Decomposition", arXiv:2405.19553, https://arxiv.org/abs/2405.19553. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19553.Defs
public import Papers.arxiv_2405_19553.LpNormTools

import TauCeti.MeasureTheory.Integral.Bind

/-!
# Basic API for Core-Based Reversible Continuous-Time Markov Semigroups

Provides basic core closure, generator linearity, Markov kernel, stationarity, and semigroup
composition lemmas for `ReversibleMarkovSemigroup` and `dirichletFormGen` defined in
`Papers.arxiv_2405_19553.Defs`.

## Main declarations

- `Papers.arxiv_2405_19553.ReversibleMarkovSemigroup.core_one`,
  `Papers.arxiv_2405_19553.ReversibleMarkovSemigroup.core_neg`,
  `Papers.arxiv_2405_19553.ReversibleMarkovSemigroup.core_sub`: basic core algebraic closure.
- `Papers.arxiv_2405_19553.ReversibleMarkovSemigroup.L_neg`,
  `Papers.arxiv_2405_19553.ReversibleMarkovSemigroup.L_sub`: generator linearity helpers.
- `Papers.arxiv_2405_19553.ReversibleMarkovSemigroup.isMarkovKernel`,
  `Papers.arxiv_2405_19553.ReversibleMarkovSemigroup.invariant`,
  `Papers.arxiv_2405_19553.ReversibleMarkovSemigroup.semigroup_zero`,
  `Papers.arxiv_2405_19553.ReversibleMarkovSemigroup.semigroup_add`,
  `Papers.arxiv_2405_19553.ReversibleMarkovSemigroup.integral_semigroup`: kernel, stationarity,
  and semigroup action lemmas.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_19553

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

section SemigroupBasic

variable {E : Type*} [MeasurableSpace E] {π : Measure E}

/-- Constant `1` observable belongs to `S.InCore`. -/
lemma ReversibleMarkovSemigroup.core_one (S : ReversibleMarkovSemigroup π) :
    S.InCore (fun _ ↦ 1) :=
  S.core_const 1

/-- Core is closed under negation. -/
lemma ReversibleMarkovSemigroup.core_neg (S : ReversibleMarkovSemigroup π)
    {f : E → ℝ} (hf : S.InCore f) : S.InCore (-f) := by
  have heq : -f = fun y ↦ (-1 : ℝ) * f y := by ext y; simp
  rw [heq]
  exact S.core_smul (-1) hf

/-- Core is closed under pointwise subtraction. -/
lemma ReversibleMarkovSemigroup.core_sub (S : ReversibleMarkovSemigroup π)
    {f g : E → ℝ} (hf : S.InCore f) (hg : S.InCore g) : S.InCore (f - g) := by
  have heq : f - g = f + fun y ↦ (-1 : ℝ) * g y := by
    ext y; simp [Pi.sub_apply, Pi.add_apply]; ring
  rw [heq]
  exact S.core_add hf (S.core_smul (-1) hg)

/-- Generator negation equivariance on core observables. -/
lemma ReversibleMarkovSemigroup.L_neg (S : ReversibleMarkovSemigroup π)
    {f : E → ℝ} (hf : S.InCore f) (x : E) : S.L (-f) x = -S.L f x := by
  have heq : -f = fun y ↦ (-1 : ℝ) * f y := by ext y; simp
  rw [heq, S.L_smul (-1) hf x]
  ring

/-- Generator subtractivity on core observables. -/
lemma ReversibleMarkovSemigroup.L_sub (S : ReversibleMarkovSemigroup π)
    {f g : E → ℝ} (hf : S.InCore f) (hg : S.InCore g) (x : E) :
    S.L (f - g) x = S.L f x - S.L g x := by
  have heq : f - g = f + fun y ↦ (-1 : ℝ) * g y := by
    ext y; simp [Pi.sub_apply, Pi.add_apply]; ring
  rw [heq, S.L_add hf (S.core_smul (-1) hg) x, S.L_smul (-1) hg x]
  ring

/-- `P_t` is a Markov kernel for `t ≥ 0`. -/
lemma ReversibleMarkovSemigroup.isMarkovKernel (S : ReversibleMarkovSemigroup π)
    {t : ℝ} (ht : 0 ≤ t) : IsMarkovKernel (S.P t) :=
  S.isMarkovSemigroup.isMarkovKernel ht

/-- Stationarity of `π` under `S.P t` for `t ≥ 0`. -/
lemma ReversibleMarkovSemigroup.invariant (S : ReversibleMarkovSemigroup π)
    {t : ℝ} (ht : 0 ≤ t) : (S.P t).Invariant π :=
  have := S.isMarkovKernel ht
  (S.isReversible ht).invariant

/-- Evaluation at `t = 0`: `(P_0 f)(x) = f(x)` for measurable `f`. -/
lemma ReversibleMarkovSemigroup.semigroup_zero (S : ReversibleMarkovSemigroup π)
    {f : E → ℝ} (hf : Measurable f) (x : E) :
    markovStepOp (S.P 0) f x = f x := by
  rw [S.isMarkovSemigroup.zero_eq_id, ← Kernel.one_def, markovStepOp_one f x hf]

/-- Semigroup action composition `P_{s+t} f = P_s (P_t f)` for `s, t ≥ 0`. -/
lemma ReversibleMarkovSemigroup.semigroup_add (S : ReversibleMarkovSemigroup π)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {f : E → ℝ} (hf : IsBoundedMeasurable f) (x : E) :
    markovStepOp (S.P (s + t)) f x = markovStepOp (S.P s) (markovStepOp (S.P t) f) x := by
  have := S.isMarkovKernel hs
  have := S.isMarkovKernel ht
  rw [S.isMarkovSemigroup.add_eq_comp hs ht, markovStepOp_comp (S.P t) (S.P s) hf x]

end SemigroupBasic

section SemigroupIntegral

variable {E : Type*} [MeasurableSpace E] {π : Measure E} [IsProbabilityMeasure π]

/-- Expectation conservation `∫ (P_t f) dπ = ∫ f dπ` for `t ≥ 0`. -/
lemma ReversibleMarkovSemigroup.integral_semigroup (S : ReversibleMarkovSemigroup π)
    {t : ℝ} (ht : 0 ≤ t) {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    ∫ x, markovStepOp (S.P t) f x ∂π = ∫ x, f x ∂π := by
  have := S.isMarkovKernel ht
  have : IsFiniteMeasure (π.bind (S.P t)) := inferInstance
  have hbind : ∫ x, f x ∂(π.bind (S.P t)) = ∫ x, markovStepOp (S.P t) f x ∂π := by
    rw [Measure.integral_bind (Kernel.aemeasurable (S.P t)) hf.integrable_finite]
    rfl
  rw [← hbind, (S.invariant ht).def]

end SemigroupIntegral

end Papers.arxiv_2405_19553
