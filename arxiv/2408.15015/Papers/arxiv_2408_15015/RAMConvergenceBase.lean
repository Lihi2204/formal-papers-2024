module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Serra, Photios A. Stavrou, Marios
   Kountouris, "Alternating Minimization Schemes for Computing Rate-Distortion-Perception
   Functions With f -Divergence Perception Constraints", arXiv:2408.15015v1,
   https://arxiv.org/abs/2408.15015v1, DOI: https://doi.org/10.1109/tit.2025.3604602. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15015.OAMConvergence

import Mathlib.Basic.Real.Basic
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Relaxed Alternating Minimization (RAM) Iterates, Lower Bounds, and Quasi-Fejér Descent

Sections 1 and 2 of the Relaxed Alternating Minimization (RAM) convergence analysis
(`\label{sec: RAM}`, `\label{th:RAM}`, and Appendix `\label{proof:BA Convergence Approximate}` in
`main.tex` lines 436–460 and 1047–1117), generalized to arbitrary
convex subgradient selections `df` without differentiability assumptions on `f`, together with the
`deriv f` specializations:
1. RAM iterates `ramMarginalSeqWith` / `ramMarginalSeq`, `ramChannelSeqWith` / `ramChannelSeq`,
   relaxed dual Lyapunov sequence `ramWSeqWith` / `ramWSeq`, reference joint KL `ramKlStarWith` /
   `ramKlStar`, and the lower bound $V^* \le \tilde{W}[\tilde{q}_Y^{(n)}]$
   (`doubleObj_le_ramWSeqWith`).
2. One-step quasi-Fejér KL + Bregman descent (`ram_klStarWith_one_step`,
   `ramKlStarWith_quasi_fejer_step`), telescoping sum bound `sum_ramWSeqWith_sub_le`, and
   convergence `tendsto_ramWSeqWith` under standard Lean axioms.

## Formalization notes
* In `\label{th:RAM}` (`line 449`) and `\label{proof:BA Convergence Approximate}`
  (`lines 1070–1073, 1114`), the paper inconsistently omits tildes on $\tilde{q}_Y^{(n+1)}$ and
  drops the multiplier $s_P$ on line 1114; the exact error term is
  $s_P B_{f, \partial f}(\tilde{q}_Y^{(n+1)} \Vert v[\tilde{q}_Y^{(n)}]; p_X)$. Also `v` must be
  strictly positive so $p_X(y)/v(y)$ is defined. -/

public section
noncomputable section

namespace Papers.arxiv_2408_15015

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. RAM Iterates, Relaxed W-Functional, and Lower Bounds (`lines 439–450, 1049–1095`) -/

section RAMIterates
variable {X : Type*} [Fintype X]

/-- Subgradient-parameterized RAM output-marginal sequence
$n \mapsto \tilde{q}_Y^{(n)} : \mathrm{PMF}\,X$ starting at `h₀` and iterating
`u ↦ rdpfTiltedMarginalWith d f df p_X s_D s_P u (v u)`. -/
def ramMarginalSeqWith (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (v : PMF X → X → ℝ) (h₀ : PMF X) : ℕ → PMF X :=
  Nat.rec h₀ (fun _ prev ↦ rdpfTiltedMarginalWith d f df p_X s_D s_P prev (v prev))

/-- Definitional unfolding of `ramMarginalSeqWith`. -/
theorem ramMarginalSeqWith_def (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (v : PMF X → X → ℝ) (h₀ : PMF X) :
    ramMarginalSeqWith d f df p_X s_D s_P v h₀ =
      Nat.rec h₀ (fun _ prev ↦ rdpfTiltedMarginalWith d f df p_X s_D s_P prev (v prev)) := by
  rfl

/-- Initial iterate of `ramMarginalSeqWith` is `h₀`. -/
@[simp, grind =] theorem ramMarginalSeqWith_zero (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P : ℝ) (v : PMF X → X → ℝ) (h₀ : PMF X) :
    ramMarginalSeqWith d f df p_X s_D s_P v h₀ 0 = h₀ := by rfl

/-- Recursive step of `ramMarginalSeqWith`. -/
@[simp, grind =] theorem ramMarginalSeqWith_succ (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P : ℝ) (v : PMF X → X → ℝ) (h₀ : PMF X) (n : ℕ) :
    ramMarginalSeqWith d f df p_X s_D s_P v h₀ (n + 1) =
      rdpfTiltedMarginalWith d f df p_X s_D s_P (ramMarginalSeqWith d f df p_X s_D s_P v h₀ n)
        (v (ramMarginalSeqWith d f df p_X s_D s_P v h₀ n)) := by rfl

/-- RAM output-marginal sequence $n \mapsto \tilde{q}_Y^{(n)} : \mathrm{PMF}\,X$ starting at `h₀`
and iterating `u ↦ rdpfTiltedMarginal d f p_X s_D s_P u (v u)`. -/
def ramMarginalSeq (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (v : PMF X → X → ℝ) (h₀ : PMF X) : ℕ → PMF X :=
  ramMarginalSeqWith d f (deriv f) p_X s_D s_P v h₀

/-- `ramMarginalSeqWith` with `deriv f` coincides with `ramMarginalSeq`. -/
@[simp, grind =] theorem ramMarginalSeqWith_deriv (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P : ℝ) (v : PMF X → X → ℝ) (h₀ : PMF X) :
    ramMarginalSeqWith d f (deriv f) p_X s_D s_P v h₀ =
      ramMarginalSeq d f p_X s_D s_P v h₀ := by rfl

/-- Definitional unfolding of `ramMarginalSeq`. -/
theorem ramMarginalSeq_def (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (v : PMF X → X → ℝ) (h₀ : PMF X) :
    ramMarginalSeq d f p_X s_D s_P v h₀ =
      Nat.rec h₀ (fun _ prev ↦ rdpfTiltedMarginal d f p_X s_D s_P prev (v prev)) := by
  simp only [ramMarginalSeq, ramMarginalSeqWith_def, rdpfTiltedMarginalWith_deriv]

/-- Initial iterate of `ramMarginalSeq` is `h₀`. -/
@[simp, grind =] theorem ramMarginalSeq_zero (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P : ℝ) (v : PMF X → X → ℝ) (h₀ : PMF X) :
    ramMarginalSeq d f p_X s_D s_P v h₀ 0 = h₀ := by rfl

/-- Recursive step of `ramMarginalSeq`. -/
@[simp, grind =] theorem ramMarginalSeq_succ (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P : ℝ) (v : PMF X → X → ℝ) (h₀ : PMF X) (n : ℕ) :
    ramMarginalSeq d f p_X s_D s_P v h₀ (n + 1) =
      rdpfTiltedMarginal d f p_X s_D s_P (ramMarginalSeq d f p_X s_D s_P v h₀ n)
        (v (ramMarginalSeq d f p_X s_D s_P v h₀ n)) := by
  simp only [ramMarginalSeq, ramMarginalSeqWith_succ, rdpfTiltedMarginalWith_deriv]

/-- Subgradient-parameterized RAM channel sequence
$n \mapsto \tilde{Q}^{(n+1)} = \tilde{Q}[\tilde{q}_Y^{(n)}]$. -/
def ramChannelSeqWith (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (v : PMF X → X → ℝ) (h₀ : PMF X) (n : ℕ) : DiscreteChannel X X :=
  rdpfTiltedChannelWith d f df p_X s_D s_P (ramMarginalSeqWith d f df p_X s_D s_P v h₀ n)
    (v (ramMarginalSeqWith d f df p_X s_D s_P v h₀ n))

/-- Definitional unfolding of `ramChannelSeqWith`. -/
theorem ramChannelSeqWith_def (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (v : PMF X → X → ℝ) (h₀ : PMF X) :
    ramChannelSeqWith d f df p_X s_D s_P v h₀ = fun n ↦
      rdpfTiltedChannelWith d f df p_X s_D s_P (ramMarginalSeqWith d f df p_X s_D s_P v h₀ n)
        (v (ramMarginalSeqWith d f df p_X s_D s_P v h₀ n)) := by rfl

/-- Evaluation of `ramChannelSeqWith` at index `n`. -/
@[simp, grind =] theorem ramChannelSeqWith_apply (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P : ℝ) (v : PMF X → X → ℝ) (h₀ : PMF X) (n : ℕ) :
    ramChannelSeqWith d f df p_X s_D s_P v h₀ n =
      rdpfTiltedChannelWith d f df p_X s_D s_P (ramMarginalSeqWith d f df p_X s_D s_P v h₀ n)
        (v (ramMarginalSeqWith d f df p_X s_D s_P v h₀ n)) := by rfl

/-- RAM channel sequence $n \mapsto \tilde{Q}^{(n+1)} = \tilde{Q}[\tilde{q}_Y^{(n)}]$. -/
def ramChannelSeq (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (v : PMF X → X → ℝ) (h₀ : PMF X) (n : ℕ) : DiscreteChannel X X :=
  ramChannelSeqWith d f (deriv f) p_X s_D s_P v h₀ n

/-- `ramChannelSeqWith` with `deriv f` coincides with `ramChannelSeq`. -/
@[simp, grind =] theorem ramChannelSeqWith_deriv (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P : ℝ) (v : PMF X → X → ℝ) (h₀ : PMF X) :
    ramChannelSeqWith d f (deriv f) p_X s_D s_P v h₀ =
      ramChannelSeq d f p_X s_D s_P v h₀ := by rfl

/-- Definitional unfolding of `ramChannelSeq`. -/
theorem ramChannelSeq_def (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (v : PMF X → X → ℝ) (h₀ : PMF X) :
    ramChannelSeq d f p_X s_D s_P v h₀ = fun n ↦
      rdpfTiltedChannel d f p_X s_D s_P (ramMarginalSeq d f p_X s_D s_P v h₀ n)
        (v (ramMarginalSeq d f p_X s_D s_P v h₀ n)) := by
  funext n
  simp only [ramChannelSeq, ramChannelSeqWith_apply, rdpfTiltedChannelWith_deriv,
    ramMarginalSeqWith_deriv]

/-- Evaluation of `ramChannelSeq` at index `n`. -/
@[simp, grind =] theorem ramChannelSeq_apply (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P : ℝ) (v : PMF X → X → ℝ) (h₀ : PMF X) (n : ℕ) :
    ramChannelSeq d f p_X s_D s_P v h₀ n =
      rdpfTiltedChannel d f p_X s_D s_P (ramMarginalSeq d f p_X s_D s_P v h₀ n)
        (v (ramMarginalSeq d f p_X s_D s_P v h₀ n)) := by
  simp only [ramChannelSeq, ramChannelSeqWith_apply, rdpfTiltedChannelWith_deriv,
    ramMarginalSeqWith_deriv]

/-- Subgradient-parameterized relaxed dual Lyapunov functional
$\tilde{W}_{f, \partial f}[\tilde{q}_Y^{(n)}]$ (`\label{eq: W_tilde}`). -/
def ramWSeqWith (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (v : PMF X → X → ℝ) (h₀ : PMF X) (n : ℕ) : ℝ :=
  ramWFunctionalWith d f df p_X s_D s_P (ramMarginalSeqWith d f df p_X s_D s_P v h₀ n)
    (v (ramMarginalSeqWith d f df p_X s_D s_P v h₀ n))

/-- Definitional unfolding of `ramWSeqWith`. -/
theorem ramWSeqWith_def (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (v : PMF X → X → ℝ) (h₀ : PMF X) :
    ramWSeqWith d f df p_X s_D s_P v h₀ = fun n ↦
      ramWFunctionalWith d f df p_X s_D s_P (ramMarginalSeqWith d f df p_X s_D s_P v h₀ n)
        (v (ramMarginalSeqWith d f df p_X s_D s_P v h₀ n)) := by rfl

/-- Evaluation of `ramWSeqWith` at index `n`. -/
@[simp, grind =] theorem ramWSeqWith_apply (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P : ℝ) (v : PMF X → X → ℝ) (h₀ : PMF X) (n : ℕ) :
    ramWSeqWith d f df p_X s_D s_P v h₀ n =
      ramWFunctionalWith d f df p_X s_D s_P (ramMarginalSeqWith d f df p_X s_D s_P v h₀ n)
        (v (ramMarginalSeqWith d f df p_X s_D s_P v h₀ n)) := by rfl

/-- Relaxed dual Lyapunov functional $\tilde{W}[\tilde{q}_Y^{(n)}]$ (`\label{eq: W_tilde}`). -/
def ramWSeq (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (v : PMF X → X → ℝ) (h₀ : PMF X) (n : ℕ) : ℝ :=
  ramWSeqWith d f (deriv f) p_X s_D s_P v h₀ n

/-- `ramWSeqWith` with `deriv f` coincides with `ramWSeq`. -/
@[simp, grind =] theorem ramWSeqWith_deriv (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P : ℝ) (v : PMF X → X → ℝ) (h₀ : PMF X) :
    ramWSeqWith d f (deriv f) p_X s_D s_P v h₀ = ramWSeq d f p_X s_D s_P v h₀ := by rfl

/-- Definitional unfolding of `ramWSeq`. -/
theorem ramWSeq_def (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (v : PMF X → X → ℝ) (h₀ : PMF X) :
    ramWSeq d f p_X s_D s_P v h₀ = fun n ↦
      ramWFunctional d f p_X s_D s_P (ramMarginalSeq d f p_X s_D s_P v h₀ n)
        (v (ramMarginalSeq d f p_X s_D s_P v h₀ n)) := by
  funext n
  simp only [ramWSeq, ramWSeqWith_apply, ramWFunctionalWith_deriv, ramMarginalSeqWith_deriv]

/-- Evaluation of `ramWSeq` at index `n`. -/
@[simp, grind =] theorem ramWSeq_apply (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P : ℝ) (v : PMF X → X → ℝ) (h₀ : PMF X) (n : ℕ) :
    ramWSeq d f p_X s_D s_P v h₀ n =
      ramWFunctional d f p_X s_D s_P (ramMarginalSeq d f p_X s_D s_P v h₀ n)
        (v (ramMarginalSeq d f p_X s_D s_P v h₀ n)) := by
  simp only [ramWSeq, ramWSeqWith_apply, ramWFunctionalWith_deriv, ramMarginalSeqWith_deriv]

/-- Every RAM marginal iterate `ramMarginalSeqWith ... n` has strictly positive entries
when `h₀` does. -/
theorem ramMarginalSeqWith_pos (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (v : PMF X → X → ℝ) {h₀ : PMF X} (hh₀ : ∀ y, h₀ y ≠ 0) :
    ∀ n y, ramMarginalSeqWith d f df p_X s_D s_P v h₀ n y ≠ 0 := by
  intro n; induction n with
  | zero => exact hh₀
  | succ k ih =>
    intro y; rw [ramMarginalSeqWith_succ, Ne, rdpfTiltedMarginalWith_eq_zero_iff]; exact ih y

/-- Every RAM marginal iterate `ramMarginalSeq ... n` has strictly positive entries
when `h₀` does. -/
theorem ramMarginalSeq_pos (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (v : PMF X → X → ℝ) {h₀ : PMF X} (hh₀ : ∀ y, h₀ y ≠ 0) :
    ∀ n y, ramMarginalSeq d f p_X s_D s_P v h₀ n y ≠ 0 :=
  ramMarginalSeqWith_pos d f (deriv f) p_X s_D s_P v hh₀

/-- Every RAM channel iterate `ramChannelSeqWith ... n` has strictly positive entries
when `h₀` does. -/
theorem ramChannelSeqWith_pos (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (v : PMF X → X → ℝ) {h₀ : PMF X} (hh₀ : ∀ y, h₀ y ≠ 0) :
    ∀ n x y, ramChannelSeqWith d f df p_X s_D s_P v h₀ n x y ≠ 0 := fun n x y ↦ by
  rw [ramChannelSeqWith_apply, Ne, rdpfTiltedChannelWith_eq_zero_iff]
  exact ramMarginalSeqWith_pos d f df p_X s_D s_P v hh₀ n y

/-- Every RAM channel iterate `ramChannelSeq ... n` has strictly positive entries
when `h₀` does. -/
theorem ramChannelSeq_pos (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (v : PMF X → X → ℝ) {h₀ : PMF X} (hh₀ : ∀ y, h₀ y ≠ 0) :
    ∀ n x y, ramChannelSeq d f p_X s_D s_P v h₀ n x y ≠ 0 :=
  ramChannelSeqWith_pos d f (deriv f) p_X s_D s_P v hh₀

/-- Output marginal of `ramChannelSeqWith ... n` equals `ramMarginalSeqWith ... (n + 1)`. -/
theorem channelOutputPMF_ramChannelSeqWith (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P : ℝ) (v : PMF X → X → ℝ) (h₀ : PMF X) (n : ℕ) :
    channelOutputPMF p_X (ramChannelSeqWith d f df p_X s_D s_P v h₀ n) =
      ramMarginalSeqWith d f df p_X s_D s_P v h₀ (n + 1) := by
  rw [ramChannelSeqWith_apply, ramMarginalSeqWith_succ, rdpfTiltedMarginalWith_def]

/-- Output marginal of `ramChannelSeq ... n` equals `ramMarginalSeq ... (n + 1)`. -/
theorem channelOutputPMF_ramChannelSeq (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (v : PMF X → X → ℝ) (h₀ : PMF X) (n : ℕ) :
    channelOutputPMF p_X (ramChannelSeq d f p_X s_D s_P v h₀ n) =
      ramMarginalSeq d f p_X s_D s_P v h₀ (n + 1) :=
  channelOutputPMF_ramChannelSeqWith d f (deriv f) p_X s_D s_P v h₀ n

/-- Multiplicative update formula for `ramMarginalSeqWith` (`\label{alg: RAM}`, line 524). -/
theorem ramMarginalSeqWith_toReal_eq_mul_rdpfCoeffCWith (d : X → X → ℝ) (f df : ℝ → ℝ)
    (p_X : PMF X) (s_D s_P : ℝ) (v : PMF X → X → ℝ) (h₀ : PMF X) (n : ℕ) (y : X) :
    (ramMarginalSeqWith d f df p_X s_D s_P v h₀ (n + 1) y).toReal =
      (ramMarginalSeqWith d f df p_X s_D s_P v h₀ n y).toReal *
        rdpfCoeffCWith d f df p_X s_D s_P
          (fun i ↦ (ramMarginalSeqWith d f df p_X s_D s_P v h₀ n i).toReal)
          (v (ramMarginalSeqWith d f df p_X s_D s_P v h₀ n)) y := by
  rw [ramMarginalSeqWith_succ, rdpfTiltedMarginalWith_toReal_eq_mul_rdpfCoeffCWith]

/-- Multiplicative update formula for `ramMarginalSeq` (`\label{alg: RAM}`, line 524). -/
theorem ramMarginalSeq_toReal_eq_mul_rdpfCoeffC (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P : ℝ) (v : PMF X → X → ℝ) (h₀ : PMF X) (n : ℕ) (y : X) :
    (ramMarginalSeq d f p_X s_D s_P v h₀ (n + 1) y).toReal =
      (ramMarginalSeq d f p_X s_D s_P v h₀ n y).toReal *
        rdpfCoeffC d f p_X s_D s_P
          (fun i ↦ (ramMarginalSeq d f p_X s_D s_P v h₀ n i).toReal)
          (v (ramMarginalSeq d f p_X s_D s_P v h₀ n)) y := by
  simpa only [ramMarginalSeqWith_deriv, rdpfCoeffCWith_deriv] using
    ramMarginalSeqWith_toReal_eq_mul_rdpfCoeffCWith d f (deriv f) p_X s_D s_P v h₀ n y

end RAMIterates

section RAMKLAndLowerBound
variable {X : Type*} [Fintype X] [MeasurableSpace X]

/-- Subgradient-parameterized reference joint KL divergence
$\mathrm{KL}(p_X Q^* \Vert p_X \tilde{Q}^{(n+1)})_{\mathbb{R}}$. -/
def ramKlStarWith (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (v : PMF X → X → ℝ) (h₀ : PMF X) (Qstar : DiscreteChannel X X) (n : ℕ) : ℝ :=
  channelJointKL p_X Qstar (ramChannelSeqWith d f df p_X s_D s_P v h₀ n)

/-- Definitional unfolding of `ramKlStarWith`. -/
theorem ramKlStarWith_def (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (v : PMF X → X → ℝ) (h₀ : PMF X) (Qstar : DiscreteChannel X X) :
    ramKlStarWith d f df p_X s_D s_P v h₀ Qstar = fun n ↦
      channelJointKL p_X Qstar (ramChannelSeqWith d f df p_X s_D s_P v h₀ n) := by rfl

/-- Evaluation of `ramKlStarWith` at index `n`. -/
@[simp, grind =] theorem ramKlStarWith_apply (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P : ℝ) (v : PMF X → X → ℝ) (h₀ : PMF X) (Qstar : DiscreteChannel X X) (n : ℕ) :
    ramKlStarWith d f df p_X s_D s_P v h₀ Qstar n =
      channelJointKL p_X Qstar (ramChannelSeqWith d f df p_X s_D s_P v h₀ n) := by rfl

/-- Reference joint KL divergence
$\mathrm{KL}(p_X Q^* \Vert p_X \tilde{Q}^{(n+1)})_{\mathbb{R}}$. -/
def ramKlStar (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (v : PMF X → X → ℝ) (h₀ : PMF X) (Qstar : DiscreteChannel X X) (n : ℕ) : ℝ :=
  ramKlStarWith d f (deriv f) p_X s_D s_P v h₀ Qstar n

/-- `ramKlStarWith` with `deriv f` coincides with `ramKlStar`. -/
@[simp, grind =] theorem ramKlStarWith_deriv (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P : ℝ) (v : PMF X → X → ℝ) (h₀ : PMF X) (Qstar : DiscreteChannel X X) :
    ramKlStarWith d f (deriv f) p_X s_D s_P v h₀ Qstar =
      ramKlStar d f p_X s_D s_P v h₀ Qstar := by rfl

/-- Definitional unfolding of `ramKlStar`. -/
theorem ramKlStar_def (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (v : PMF X → X → ℝ) (h₀ : PMF X) (Qstar : DiscreteChannel X X) :
    ramKlStar d f p_X s_D s_P v h₀ Qstar = fun n ↦
      channelJointKL p_X Qstar (ramChannelSeq d f p_X s_D s_P v h₀ n) := by rfl

/-- Evaluation of `ramKlStar` at index `n`. -/
@[simp, grind =] theorem ramKlStar_apply (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P : ℝ) (v : PMF X → X → ℝ) (h₀ : PMF X) (Qstar : DiscreteChannel X X) (n : ℕ) :
    ramKlStar d f p_X s_D s_P v h₀ Qstar n =
      channelJointKL p_X Qstar (ramChannelSeq d f p_X s_D s_P v h₀ n) := by rfl

/-- `ramKlStarWith` is always nonnegative. -/
theorem ramKlStarWith_nonneg (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (v : PMF X → X → ℝ) (h₀ : PMF X) (Qstar : DiscreteChannel X X) (n : ℕ) :
    0 ≤ ramKlStarWith d f df p_X s_D s_P v h₀ Qstar n := by
  rw [ramKlStarWith_apply]; exact channelJointKL_nonneg ..

/-- `ramKlStar` is always nonnegative. -/
theorem ramKlStar_nonneg (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (v : PMF X → X → ℝ) (h₀ : PMF X) (Qstar : DiscreteChannel X X) (n : ℕ) :
    0 ≤ ramKlStar d f p_X s_D s_P v h₀ Qstar n :=
  ramKlStarWith_nonneg d f (deriv f) p_X s_D s_P v h₀ Qstar n

end RAMKLAndLowerBound

section RAMLowerBoundMeasurable
variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
private lemma ram_mul_fdiv_ne_top {f : ℝ → ℝ} (df : ℝ → ℝ) (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (d : X → X → ℝ) (s_D s_P : ℝ) (v : PMF X → X → ℝ) {p_X h₀ : PMF X}
    (hp : ∀ x, p_X x ≠ 0) (hh₀ : ∀ y, h₀ y ≠ 0) (n : ℕ) :
    ENNReal.ofReal s_P * pmfFDiv f p_X
        (channelOutputPMF p_X (ramChannelSeqWith d f df p_X s_D s_P v h₀ n)) ≠ ⊤ := by
  rw [channelOutputPMF_ramChannelSeqWith]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (pmfFDivReal_eq_sum_of_forall_ne_zero hf hf1 hp
      (ramMarginalSeqWith_pos d f df p_X s_D s_P v hh₀ (n + 1))).1

/-- Exact primal double-objective representation of `ramWFunctionalWith`
(without differentiability):
$\tilde{W}_{f, \partial f}[u, r] = \mathrm{rdpfDoubleObjReal}(Q_{\partial f}[u, r], u)$. -/
theorem ramWFunctionalWith_eq_doubleObjReal {f : ℝ → ℝ} (df : ℝ → ℝ)
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (d : X → X → ℝ) (s_D s_P : ℝ) {p_X u : PMF X} (hp : ∀ x, p_X x ≠ 0) (hu : ∀ y, u y ≠ 0)
    {r : X → ℝ} (hr : ∀ y, 0 < r y) :
    ramWFunctionalWith d f df p_X s_D s_P u r =
      rdpfDoubleObjReal d f p_X 0 0 s_D s_P (rdpfTiltedChannelWith d f df p_X s_D s_P u r) u := by
  set q := rdpfTiltedMarginalWith d f df p_X s_D s_P u r
  have hq_ne : ∀ y, q y ≠ 0 := fun y h0 ↦
    hu y ((rdpfTiltedMarginalWith_eq_zero_iff d f df p_X s_D s_P u r y).mp h0)
  have hKL := (channelKL_rdpfTiltedChannelWith_toReal d f df p_X s_D s_P u r).2
  have hfdiv := (pmfFDivReal_eq_sum_of_forall_ne_zero hf hf1 hp hq_ne).2
  have hdiff_sum : (∑ y : X, (q y).toReal * ((p_X y).toReal / r y) *
          df ((p_X y).toReal / r y)) +
      (∑ y : X, (q y).toReal * (f ((p_X y).toReal / (q y).toReal) -
          f ((p_X y).toReal / r y))) =
      pmfFDivReal f p_X q -
        ∑ y : X, (q y).toReal * fDivDualTiltWith f df (p_X y).toReal (r y) := by
    rw [hfdiv, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by
      rw [fDivDualTiltWith_def]; field_simp [(hr y).ne']; ring
  rw [ramWFunctionalWith_def, rdpfDoubleObjReal_def, hKL, ← rdpfTiltedMarginalWith_def]
  simp only [sub_zero]; linear_combination s_P * hdiff_sum

/-- Exact primal double-objective representation of `ramWFunctional`:
$\tilde{W}[u, r] = \mathrm{rdpfDoubleObjReal}(Q[u, r], u)$. -/
theorem ramWFunctional_eq_doubleObjReal {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0)
    (d : X → X → ℝ) (s_D s_P : ℝ) {p_X u : PMF X} (hp : ∀ x, p_X x ≠ 0) (hu : ∀ y, u y ≠ 0)
    {r : X → ℝ} (hr : ∀ y, 0 < r y) :
    ramWFunctional d f p_X s_D s_P u r =
      rdpfDoubleObjReal d f p_X 0 0 s_D s_P (rdpfTiltedChannel d f p_X s_D s_P u r) u := by
  simpa only [ramWFunctionalWith_deriv, rdpfTiltedChannelWith_deriv] using
    ramWFunctionalWith_eq_doubleObjReal (deriv f) hf hf1 d s_D s_P hp hu hr

/-- Primal double-objective identity for `ramWSeqWith` (without differentiability). -/
theorem ramWSeqWith_eq_doubleObjReal {f : ℝ → ℝ} (df : ℝ → ℝ) (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (d : X → X → ℝ) (s_D s_P : ℝ) (v : PMF X → X → ℝ) {p_X h₀ : PMF X}
    (hp : ∀ x, p_X x ≠ 0) (hh₀ : ∀ y, h₀ y ≠ 0) (n : ℕ)
    (hv : ∀ y, 0 < v (ramMarginalSeqWith d f df p_X s_D s_P v h₀ n) y) :
    ramWSeqWith d f df p_X s_D s_P v h₀ n =
      rdpfDoubleObjReal d f p_X 0 0 s_D s_P
        (ramChannelSeqWith d f df p_X s_D s_P v h₀ n)
        (ramMarginalSeqWith d f df p_X s_D s_P v h₀ n) := by
  rw [ramWSeqWith_apply, ramChannelSeqWith_apply]
  exact ramWFunctionalWith_eq_doubleObjReal df hf hf1 d s_D s_P hp
    (ramMarginalSeqWith_pos d f df p_X s_D s_P v hh₀ n) hv

/-- Primal double-objective identity for `ramWSeq`. -/
theorem ramWSeq_eq_doubleObjReal {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (d : X → X → ℝ) (s_D s_P : ℝ) (v : PMF X → X → ℝ) {p_X h₀ : PMF X}
    (hp : ∀ x, p_X x ≠ 0) (hh₀ : ∀ y, h₀ y ≠ 0) (n : ℕ)
    (hv : ∀ y, 0 < v (ramMarginalSeq d f p_X s_D s_P v h₀ n) y) :
    ramWSeq d f p_X s_D s_P v h₀ n =
      rdpfDoubleObjReal d f p_X 0 0 s_D s_P
        (ramChannelSeq d f p_X s_D s_P v h₀ n) (ramMarginalSeq d f p_X s_D s_P v h₀ n) :=
  ramWSeqWith_eq_doubleObjReal (deriv f) hf hf1 d s_D s_P v hp hh₀ n hv

/-- Dual comparison $W[\tilde{q}_Y^{(n)}] \le \tilde{W}[\tilde{q}_Y^{(n)}]$ (`main.tex` L1095). -/
theorem rdpfDualObjReal_le_ramWSeq {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hdiff : DifferentiableOn ℝ f (Set.Ioi 0)) (d : X → X → ℝ) (s_D : ℝ) {s_P : ℝ}
    (hsP : 0 ≤ s_P) (v : PMF X → X → ℝ) {p_X h₀ : PMF X} (hp : ∀ x, p_X x ≠ 0)
    (hh₀ : ∀ y, h₀ y ≠ 0) (n : ℕ)
    (hv : ∀ y, 0 < v (ramMarginalSeq d f p_X s_D s_P v h₀ n) y) :
    rdpfDualObjReal d f p_X 0 0 s_D s_P (ramMarginalSeq d f p_X s_D s_P v h₀ n) ≤
      ramWSeq d f p_X s_D s_P v h₀ n := by
  set hn := ramMarginalSeq d f p_X s_D s_P v h₀ n
  set Qn := ramChannelSeq d f p_X s_D s_P v h₀ n
  have hhn_pos := ramMarginalSeq_pos d f p_X s_D s_P v hh₀ n
  rw [← rdpfDoubleObjReal_oamNextChannel_eq hf hf1 hdiff d 0 0 hsP hp hhn_pos,
    ramWSeq_eq_doubleObjReal hf hf1 d s_D s_P v hp hh₀ n hv]
  obtain ⟨_, hmarg_oam, hq_oam_pos, _⟩ :=
    oamNextMarginal_spec hf hf1 hdiff d (s_D := s_D) hsP hp hhn_pos
  have hfin_oam : ENNReal.ofReal s_P *
      pmfFDiv f p_X (channelOutputPMF p_X (oamNextChannel d f p_X s_D s_P hn)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (pmfFDivReal_eq_sum_of_forall_ne_zero hf hf1 hp (hmarg_oam ▸ hq_oam_pos)).1
  have hle :=
    (rdpfDoubleObj_oamNextChannel_le hf hf1 hdiff d 0 0 (s_D := s_D) hsP hp hhn_pos Qn).1
  have hfin_q : ENNReal.ofReal s_P * pmfFDiv f p_X (channelOutputPMF p_X Qn) ≠ ⊤ := by
    simpa only [ramChannelSeqWith_deriv] using
      ram_mul_fdiv_ne_top (deriv f) hf hf1 d s_D s_P v hp hh₀ n
  rwa [rdpfDoubleObj_eq_coe d f p_X 0 0 hsP (channelKL_ne_top fun _ _ _ _ ↦ hhn_pos _) hfin_oam,
    rdpfDoubleObj_eq_coe d f p_X 0 0 hsP (channelKL_ne_top fun _ _ _ _ ↦ hhn_pos _) hfin_q,
    EReal.coe_le_coe_iff] at hle

/-- **Unconditional global lower bound on `ramWSeqWith`** (`main.tex` line 1095, without
differentiability): for any `(Qstar, hstar)` minimizing `rdpfDoubleObj d f p_X 0 0 s_D s_P`,
`V* ≤ ramWSeqWith ... n`. -/
theorem doubleObj_le_ramWSeqWith {f : ℝ → ℝ} (df : ℝ → ℝ) (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (d : X → X → ℝ) (s_D : ℝ) {s_P : ℝ} (hsP : 0 ≤ s_P)
    (v : PMF X → X → ℝ) {p_X h₀ : PMF X} (hp : ∀ x, p_X x ≠ 0) (hh₀ : ∀ y, h₀ y ≠ 0)
    {Qstar : DiscreteChannel X X} {hstar : PMF X}
    (hmin : ∀ (Q : DiscreteChannel X X) (h : PMF X),
      rdpfDoubleObj d f p_X 0 0 s_D s_P Qstar hstar ≤ rdpfDoubleObj d f p_X 0 0 s_D s_P Q h)
    (n : ℕ) (hv : ∀ y, 0 < v (ramMarginalSeqWith d f df p_X s_D s_P v h₀ n) y) :
    rdpfDoubleObjReal d f p_X 0 0 s_D s_P Qstar hstar ≤
      ramWSeqWith d f df p_X s_D s_P v h₀ n := by
  set Qn := ramChannelSeqWith d f df p_X s_D s_P v h₀ n
  set hn := ramMarginalSeqWith d f df p_X s_D s_P v h₀ n
  have hQ₁_ne : rdpfDoubleObj d f p_X 0 0 s_D s_P (fun _ ↦ p_X) p_X ≠ ⊤ := by
    have hm : channelOutputPMF p_X (fun _ ↦ p_X) = p_X := by
      ext y; rw [channelOutputPMF_apply_fintype]; simp_rw [← Finset.sum_mul]
      rw [(tsum_fintype fun x ↦ p_X x).symm.trans p_X.tsum_coe, one_mul]
    rw [Ne, rdpfDoubleObj_eq_top_iff, not_or]
    exact ⟨channelKL_ne_top fun _ _ _ _ ↦ hp _, by rw [hm, pmfFDiv_self hf1, mul_zero]; simp⟩
  have hstar_ne := ne_top_of_le_ne_top hQ₁_ne (hmin (fun _ ↦ p_X) p_X)
  have hKL_star : channelKL p_X Qstar hstar ≠ ⊤ :=
    fun ht ↦ hstar_ne ((rdpfDoubleObj_eq_top_iff ..).mpr (Or.inl ht))
  have hdiv_star : ENNReal.ofReal s_P * pmfFDiv f p_X (channelOutputPMF p_X Qstar) ≠ ⊤ :=
    fun ht ↦ hstar_ne ((rdpfDoubleObj_eq_top_iff ..).mpr (Or.inr ht))
  have hKL_n : channelKL p_X Qn hn ≠ ⊤ :=
    channelKL_ne_top fun _ _ _ _ ↦ ramMarginalSeqWith_pos d f df p_X s_D s_P v hh₀ n _
  have hle := hmin Qn hn
  rw [rdpfDoubleObj_eq_coe d f p_X 0 0 hsP hKL_star hdiv_star,
    rdpfDoubleObj_eq_coe d f p_X 0 0 hsP hKL_n
      (ram_mul_fdiv_ne_top df hf hf1 d s_D s_P v hp hh₀ n),
    EReal.coe_le_coe_iff] at hle
  rwa [ramWSeqWith_eq_doubleObjReal df hf hf1 d s_D s_P v hp hh₀ n hv]

/-- **Unconditional global lower bound on `ramWSeq`** (`main.tex` line 1095):
for any `(Qstar, hstar)` minimizing `rdpfDoubleObj d f p_X 0 0 s_D s_P`, `V* ≤ ramWSeq ... n`. -/
theorem doubleObj_le_ramWSeq {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (d : X → X → ℝ) (s_D : ℝ) {s_P : ℝ} (hsP : 0 ≤ s_P) (v : PMF X → X → ℝ) {p_X h₀ : PMF X}
    (hp : ∀ x, p_X x ≠ 0) (hh₀ : ∀ y, h₀ y ≠ 0) {Qstar : DiscreteChannel X X} {hstar : PMF X}
    (hmin : ∀ (Q : DiscreteChannel X X) (h : PMF X),
      rdpfDoubleObj d f p_X 0 0 s_D s_P Qstar hstar ≤ rdpfDoubleObj d f p_X 0 0 s_D s_P Q h)
    (n : ℕ) (hv : ∀ y, 0 < v (ramMarginalSeq d f p_X s_D s_P v h₀ n) y) :
    rdpfDoubleObjReal d f p_X 0 0 s_D s_P Qstar hstar ≤
      ramWSeq d f p_X s_D s_P v h₀ n :=
  doubleObj_le_ramWSeqWith (deriv f) hf hf1 d s_D hsP v hp hh₀ hmin n hv

end RAMLowerBoundMeasurable

/-! ### 2. One-Step Quasi-Fejér KL + Bregman Identity and Telescoping Bound (`lines 1057–1117`) -/

section RAMQuasiFejer
variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
private lemma sum_log_channel_div_marginal_le_mutualInfo_ram {p_X : PMF X} (hp : ∀ x, p_X x ≠ 0)
    (Qstar : DiscreteChannel X X) {Q : DiscreteChannel X X} (hQ : ∀ x y, Q x y ≠ 0) {h : PMF X}
    (hh : ∀ y, h y ≠ 0) (hmarg : channelOutputPMF p_X Q = h) :
    ∑ x : X, ∑ y : X, (p_X x).toReal * (Qstar x y).toReal *
        Real.log ((Q x y).toReal / (h y).toReal) ≤
      channelMutualInfoNat p_X Qstar := by
  set hstar := channelOutputPMF p_X Qstar
  rw [channelMutualInfoNat_def]
  have hpt (x y : X) :
      (p_X x).toReal * (Qstar x y).toReal * Real.log ((Q x y).toReal / (h y).toReal) -
          (p_X x).toReal * (Qstar x y).toReal * Real.log ((Qstar x y).toReal / (hstar y).toReal) ≤
        (p_X x).toReal * (Q x y).toReal * ((hstar y).toReal / (h y).toReal) -
          (p_X x).toReal * (Qstar x y).toReal := by
    by_cases hQstar0 : Qstar x y = 0
    · simp only [hQstar0, ENNReal.toReal_zero, mul_zero, zero_mul, sub_zero]
      exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    · have hp_pos := ENNReal.toReal_pos (hp x) (p_X.apply_ne_top x)
      have hQs_pos := ENNReal.toReal_pos hQstar0 ((Qstar x).apply_ne_top y)
      have hQ_pos := ENNReal.toReal_pos (hQ x y) ((Q x).apply_ne_top y)
      have hh_pos := ENNReal.toReal_pos (hh y) (h.apply_ne_top y)
      have hstar_ne : hstar y ≠ 0 := by
        intro h0
        have hle : p_X x * Qstar x y ≤ hstar y := by
          dsimp [hstar]; rw [channelOutputPMF_apply_fintype]
          exact Finset.single_le_sum (f := fun x' ↦ p_X x' * Qstar x' y) (fun _ _ ↦ zero_le)
            (Finset.mem_univ x)
        exact mul_ne_zero (hp x) hQstar0 (le_antisymm (hle.trans_eq h0) zero_le)
      have hstar_pos := ENNReal.toReal_pos hstar_ne (hstar.apply_ne_top y)
      set r : ℝ := ((Q x y).toReal * (hstar y).toReal) / ((h y).toReal * (Qstar x y).toReal)
      have hlog_sub : Real.log ((Q x y).toReal / (h y).toReal) -
          Real.log ((Qstar x y).toReal / (hstar y).toReal) = Real.log r := by
        rw [← Real.log_div (div_pos hQ_pos hh_pos).ne' (div_pos hQs_pos hstar_pos).ne']
        congr 1; dsimp only [r]; field_simp [hh_pos.ne', hQs_pos.ne', hstar_pos.ne']
      have hmul := mul_le_mul_of_nonneg_left
        (hlog_sub.symm ▸ Real.log_le_sub_one_of_pos
          (div_pos (mul_pos hQ_pos hstar_pos) (mul_pos hh_pos hQs_pos)))
        (mul_pos hp_pos hQs_pos).le
      have hrhs : (p_X x).toReal * (Qstar x y).toReal * (r - 1) =
          (p_X x).toReal * (Q x y).toReal * ((hstar y).toReal / (h y).toReal) -
            (p_X x).toReal * (Qstar x y).toReal := by
        dsimp only [r]; field_simp [hh_pos.ne', hQs_pos.ne']
      linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun x _ ↦
    Finset.sum_le_sum (s := Finset.univ) fun y _ ↦ hpt x y
  simp_rw [Finset.sum_sub_distrib] at hsum
  have h1 : ∑ x : X, ∑ y : X, (p_X x).toReal * (Q x y).toReal *
      ((hstar y).toReal / (h y).toReal) = 1 := by
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun y _ ↦ ?_).trans hstar.sum_toReal_eq_one
    rw [← Finset.sum_mul, ← toReal_channelOutputPMF_apply, hmarg]
    exact mul_div_cancel₀ _ (ENNReal.toReal_pos (hh y) (h.apply_ne_top y)).ne'
  have h2 : ∑ x : X, ∑ y : X, (p_X x).toReal * (Qstar x y).toReal = 1 := by
    simp_rw [← Finset.mul_sum, (Qstar _).sum_toReal_eq_one, mul_one]; exact p_X.sum_toReal_eq_one
  linarith

/-- **Subgradient-parameterized one-step quasi-Fejér KL + Bregman inequality** (`\label{rhr_eq}`,
`main.tex` L1057–1107, without differentiability of `f`). -/
theorem ram_klStarWith_one_step {f : ℝ → ℝ} (df : ℝ → ℝ) (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (d : X → X → ℝ) (s_D s_P : ℝ) (v : PMF X → X → ℝ) {p_X h₀ : PMF X}
    (hp : ∀ x, p_X x ≠ 0) (hh₀ : ∀ y, h₀ y ≠ 0) (Qstar : DiscreteChannel X X) (n : ℕ)
    (hv : ∀ y, 0 < v (ramMarginalSeqWith d f df p_X s_D s_P v h₀ (n + 1)) y) :
    let hstar := channelOutputPMF p_X Qstar
    ramWSeqWith d f df p_X s_D s_P v h₀ (n + 1) -
        rdpfDoubleObjReal d f p_X 0 0 s_D s_P Qstar hstar +
        s_P * pmfFDivBregmanWith f df p_X hstar
          (v (ramMarginalSeqWith d f df p_X s_D s_P v h₀ (n + 1))) ≤
      ramKlStarWith d f df p_X s_D s_P v h₀ Qstar n -
        ramKlStarWith d f df p_X s_D s_P v h₀ Qstar (n + 1) +
        s_P * pmfFDivBregmanWith f df p_X (ramMarginalSeqWith d f df p_X s_D s_P v h₀ (n + 2))
          (v (ramMarginalSeqWith d f df p_X s_D s_P v h₀ (n + 1))) := by
  intro hstar
  set Qn := ramChannelSeqWith d f df p_X s_D s_P v h₀ n
  set Qn1 := ramChannelSeqWith d f df p_X s_D s_P v h₀ (n + 1)
  set hn1 := ramMarginalSeqWith d f df p_X s_D s_P v h₀ (n + 1)
  set hn2 := ramMarginalSeqWith d f df p_X s_D s_P v h₀ (n + 2)
  set vn1 := v hn1
  have hQn_pos := ramChannelSeqWith_pos d f df p_X s_D s_P v hh₀ n
  have hQn1_pos := ramChannelSeqWith_pos d f df p_X s_D s_P v hh₀ (n + 1)
  have hhn1_pos := ramMarginalSeqWith_pos d f df p_X s_D s_P v hh₀ (n + 1)
  let Z (x : X) : ℝ := ∑ i : X, (hn1 i).toReal * rdpfTiltAWith d f df p_X s_D s_P vn1 x i
  have hkl_diff : ramKlStarWith d f df p_X s_D s_P v h₀ Qstar (n + 1) -
      ramKlStarWith d f df p_X s_D s_P v h₀ Qstar n =
      (∑ x : X, ∑ y : X, (p_X x).toReal * (Qstar x y).toReal *
          Real.log ((Qn x y).toReal / (hn1 y).toReal)) -
        (∑ x : X, ∑ y : X, (p_X x).toReal * (Qstar x y).toReal *
          Real.log (rdpfTiltAWith d f df p_X s_D s_P vn1 x y)) +
        ∑ x : X, ∑ y : X, (p_X x).toReal * (Qstar x y).toReal * Real.log (Z x) := by
    rw [ramKlStarWith_apply, ramKlStarWith_apply,
      (channelJointKL_ne_top_and_eq_sum p_X Qstar hQn1_pos).2,
      (channelJointKL_ne_top_and_eq_sum p_X Qstar hQn_pos).2, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hQs0 : Qstar x y = 0; · simp [hQs0]
    have hQs_pos := ENNReal.toReal_pos hQs0 ((Qstar x).apply_ne_top y)
    have hQnx := ENNReal.toReal_pos (hQn_pos x y) ((Qn x).apply_ne_top y)
    have hQn1x := ENNReal.toReal_pos (hQn1_pos x y) ((Qn1 x).apply_ne_top y)
    have hhn1x := ENNReal.toReal_pos (hhn1_pos y) (hn1.apply_ne_top y)
    have hAx := rdpfTiltAWith_pos d f df p_X s_D s_P vn1 x y
    have hZx := sum_pmf_mul_rdpfTiltAWith_pos d f df p_X s_D s_P hn1 vn1 x
    have hQn1_ratio :
        (Qn1 x y).toReal = (hn1 y).toReal * rdpfTiltAWith d f df p_X s_D s_P vn1 x y / Z x := by
      dsimp only [Qn1]; rw [ramChannelSeqWith_apply, rdpfTiltedChannelWith_toReal]
    have hlog : Real.log ((Qstar x y).toReal / (Qn1 x y).toReal) -
          Real.log ((Qstar x y).toReal / (Qn x y).toReal) =
        Real.log ((Qn x y).toReal / (hn1 y).toReal) -
          Real.log (rdpfTiltAWith d f df p_X s_D s_P vn1 x y) + Real.log (Z x) := by
      rw [← Real.log_div (div_pos hQs_pos hQn1x).ne' (div_pos hQs_pos hQnx).ne',
        show ((Qstar x y).toReal / (Qn1 x y).toReal) / ((Qstar x y).toReal / (Qn x y).toReal) =
          (Qn x y).toReal / (Qn1 x y).toReal by field_simp [hQs_pos.ne', hQnx.ne', hQn1x.ne'],
        hQn1_ratio, Real.log_div hQnx.ne' (div_pos (mul_pos hhn1x hAx) hZx).ne',
        Real.log_div (mul_pos hhn1x hAx).ne' hZx.ne', Real.log_mul hhn1x.ne' hAx.ne',
        Real.log_div hQnx.ne' hhn1x.ne']; ring
    rw [← mul_sub, hlog]; ring
  have hS1 := sum_log_channel_div_marginal_le_mutualInfo_ram hp Qstar hQn_pos hhn1_pos
    (channelOutputPMF_ramChannelSeqWith d f df p_X s_D s_P v h₀ n)
  have hS2 : -(∑ x : X, ∑ y : X, (p_X x).toReal * (Qstar x y).toReal *
      Real.log (rdpfTiltAWith d f df p_X s_D s_P vn1 x y)) =
      s_D * expectedDistortion p_X Qstar d +
        s_P * ∑ y : X, (hstar y).toReal * fDivDualTiltWith f df (p_X y).toReal (vn1 y) := by
    have hd : ∑ x : X, ∑ y : X, (p_X x).toReal * (Qstar x y).toReal * (s_D * d x y) =
        s_D * expectedDistortion p_X Qstar d := by
      rw [expectedDistortion_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring
    have hg : ∑ x : X, ∑ y : X, (p_X x).toReal * (Qstar x y).toReal *
        (s_P * fDivDualTiltWith f df (p_X y).toReal (vn1 y)) =
        s_P * ∑ y : X, (hstar y).toReal * fDivDualTiltWith f df (p_X y).toReal (vn1 y) := by
      rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      dsimp only [hstar]; rw [toReal_channelOutputPMF_apply, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    have hsp : ∑ x : X, ∑ y : X, (p_X x).toReal * (Qstar x y).toReal *
        Real.log (rdpfTiltAWith d f df p_X s_D s_P vn1 x y) =
        -(∑ x : X, ∑ y : X, (p_X x).toReal * (Qstar x y).toReal * (s_D * d x y)) -
          ∑ x : X, ∑ y : X, (p_X x).toReal * (Qstar x y).toReal *
            (s_P * fDivDualTiltWith f df (p_X y).toReal (vn1 y)) := by
      simp_rw [log_rdpfTiltAWith]; rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hsp, hd, hg]; ring
  have hS3 : ∑ x : X, ∑ y : X, (p_X x).toReal * (Qstar x y).toReal * Real.log (Z x) =
      -ramWSeqWith d f df p_X s_D s_P v h₀ (n + 1) +
        s_P * ∑ y : X, (p_X y).toReal * df ((p_X y).toReal / vn1 y) +
        s_P * pmfFDivBregmanWith f df p_X hn2 vn1 := by
    have hsumZ : ∑ x : X, ∑ y : X, (p_X x).toReal * (Qstar x y).toReal * Real.log (Z x) =
        ∑ x : X, (p_X x).toReal * Real.log (Z x) := Finset.sum_congr rfl fun x _ ↦ by
      rw [show ∑ y : X, (p_X x).toReal * (Qstar x y).toReal * Real.log (Z x) =
        (p_X x).toReal * (∑ y : X, (Qstar x y).toReal) * Real.log (Z x) by
        rw [Finset.mul_sum, Finset.sum_mul], (Qstar x).sum_toReal_eq_one, mul_one]
    have hw_eq := ramWFunctionalWith_eq_bregman_add df hf hf1 d hp hhn1_pos s_D s_P hv
    dsimp only at hw_eq
    rw [← ramMarginalSeqWith_succ d f df p_X s_D s_P v h₀ (n + 1), ← ramWSeqWith_apply] at hw_eq
    have hw_eq' : ramWSeqWith d f df p_X s_D s_P v h₀ (n + 1) =
        -(∑ x : X, (p_X x).toReal * Real.log (Z x)) +
          s_P * (∑ y : X, (p_X y).toReal * df ((p_X y).toReal / vn1 y)) +
          s_P * pmfFDivBregmanWith f df p_X hn2 vn1 := hw_eq
    rw [hsumZ]; linarith
  have hobj_star : rdpfDoubleObjReal d f p_X 0 0 s_D s_P Qstar hstar =
      channelMutualInfoNat p_X Qstar + s_D * expectedDistortion p_X Qstar d +
        s_P * pmfFDivReal f p_X hstar := by
    rw [rdpfDoubleObjReal_def, ← channelMutualInfoENN_eq_channelKL_outputPMF,
      toReal_channelMutualInfoENN]; ring
  have hsb : s_P * (∑ y : X, (hstar y).toReal * fDivDualTiltWith f df (p_X y).toReal (vn1 y)) +
      s_P * (∑ y : X, (p_X y).toReal * df ((p_X y).toReal / vn1 y)) =
      s_P * pmfFDivReal f p_X hstar - s_P * pmfFDivBregmanWith f df p_X hstar vn1 := by
    have hs : (∑ y : X, ((hstar y).toReal * fDivDualTiltWith f df (p_X y).toReal (vn1 y) +
        (p_X y).toReal * df ((p_X y).toReal / vn1 y))) =
        (∑ y : X, vn1 y * f ((p_X y).toReal / vn1 y)) +
          ∑ y : X, ((hstar y).toReal - vn1 y) * fDivDualTiltWith f df (p_X y).toReal (vn1 y) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ by
        rw [fDivDualTiltWith_def]; field_simp [(hv y).ne']; ring
    rw [← mul_add, pmfFDivBregmanWith_def, fDivCoordSum_def, ← Finset.sum_add_distrib, hs]
    ring
  dsimp only [hn2, vn1] at *; linarith

/-- **One-step quasi-Fejér KL + Bregman inequality** (`\label{rhr_eq}`, `main.tex` L1057–1107). -/
theorem ram_klStar_one_step {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (d : X → X → ℝ) (s_D s_P : ℝ) (v : PMF X → X → ℝ) {p_X h₀ : PMF X}
    (hp : ∀ x, p_X x ≠ 0) (hh₀ : ∀ y, h₀ y ≠ 0) (Qstar : DiscreteChannel X X) (n : ℕ)
    (hv : ∀ y, 0 < v (ramMarginalSeq d f p_X s_D s_P v h₀ (n + 1)) y) :
    let hstar := channelOutputPMF p_X Qstar
    ramWSeq d f p_X s_D s_P v h₀ (n + 1) -
        rdpfDoubleObjReal d f p_X 0 0 s_D s_P Qstar hstar +
        s_P * pmfFDivBregman f p_X hstar
          (v (ramMarginalSeq d f p_X s_D s_P v h₀ (n + 1))) ≤
      ramKlStar d f p_X s_D s_P v h₀ Qstar n -
        ramKlStar d f p_X s_D s_P v h₀ Qstar (n + 1) +
        s_P * pmfFDivBregman f p_X (ramMarginalSeq d f p_X s_D s_P v h₀ (n + 2))
          (v (ramMarginalSeq d f p_X s_D s_P v h₀ (n + 1))) := by
  simpa only [ramWSeqWith_deriv, pmfFDivBregmanWith_deriv, ramMarginalSeqWith_deriv,
    ramKlStarWith_deriv] using
    ram_klStarWith_one_step (deriv f) hf hf1 d s_D s_P v hp hh₀ Qstar n hv

private lemma ram_one_step_drop_bregman_with {f df : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hdf : IsConvexSubgradOn f df (Set.Ioi 0)) (d : X → X → ℝ) (s_D : ℝ)
    {s_P : ℝ} (hsP : 0 ≤ s_P) (v : PMF X → X → ℝ) {p_X h₀ : PMF X} (hp : ∀ x, p_X x ≠ 0)
    (hh₀ : ∀ y, h₀ y ≠ 0) {Qstar : DiscreteChannel X X}
    (hfin : ENNReal.ofReal s_P * pmfFDiv f p_X (channelOutputPMF p_X Qstar) ≠ ⊤) (n : ℕ)
    (hv : ∀ y, 0 < v (ramMarginalSeqWith d f df p_X s_D s_P v h₀ (n + 1)) y) :
    let hstar := channelOutputPMF p_X Qstar
    ramWSeqWith d f df p_X s_D s_P v h₀ (n + 1) -
        rdpfDoubleObjReal d f p_X 0 0 s_D s_P Qstar hstar ≤
      ramKlStarWith d f df p_X s_D s_P v h₀ Qstar n -
        ramKlStarWith d f df p_X s_D s_P v h₀ Qstar (n + 1) +
        s_P * pmfFDivBregmanWith f df p_X (ramMarginalSeqWith d f df p_X s_D s_P v h₀ (n + 2))
          (v (ramMarginalSeqWith d f df p_X s_D s_P v h₀ (n + 1))) := by
  intro hstar
  have hstep := ram_klStarWith_one_step df hf hf1 d s_D s_P v hp hh₀ Qstar n hv
  have hbreg_nn : 0 ≤ s_P * pmfFDivBregmanWith f df p_X hstar
      (v (ramMarginalSeqWith d f df p_X s_D s_P v h₀ (n + 1))) := by
    rcases hsP.eq_or_lt with rfl | hsP_pos
    · simp
    · exact mul_nonneg hsP_pos.le (pmfFDivBregmanWith_nonneg hf hf1 hdf hp
        (fun ht ↦ hfin (by rw [ht, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hsP_pos).ne'])) hv)
  linarith

/-- **Subgradient-parameterized one-step quasi-Fejér KL inequality** at any global minimizer
`(Qstar, hstar)` (without differentiability of `f`). -/
theorem ramKlStarWith_quasi_fejer_step {f df : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hdf : IsConvexSubgradOn f df (Set.Ioi 0)) (d : X → X → ℝ) (s_D : ℝ)
    {s_P : ℝ} (hsP : 0 ≤ s_P) (v : PMF X → X → ℝ) {p_X h₀ : PMF X} (hp : ∀ x, p_X x ≠ 0)
    (hh₀ : ∀ y, h₀ y ≠ 0) {Qstar : DiscreteChannel X X}
    (hfin : ENNReal.ofReal s_P * pmfFDiv f p_X (channelOutputPMF p_X Qstar) ≠ ⊤)
    (hmin : ∀ (Q : DiscreteChannel X X) (h : PMF X),
      rdpfDoubleObj d f p_X 0 0 s_D s_P Qstar (channelOutputPMF p_X Qstar) ≤
        rdpfDoubleObj d f p_X 0 0 s_D s_P Q h) (n : ℕ)
    (hv : ∀ y, 0 < v (ramMarginalSeqWith d f df p_X s_D s_P v h₀ (n + 1)) y) :
    ramKlStarWith d f df p_X s_D s_P v h₀ Qstar (n + 1) ≤
      ramKlStarWith d f df p_X s_D s_P v h₀ Qstar n +
        s_P * pmfFDivBregmanWith f df p_X (ramMarginalSeqWith d f df p_X s_D s_P v h₀ (n + 2))
          (v (ramMarginalSeqWith d f df p_X s_D s_P v h₀ (n + 1))) := by
  have h1 := ram_one_step_drop_bregman_with hf hf1 hdf d s_D hsP v hp hh₀ hfin n hv
  have h2 := doubleObj_le_ramWSeqWith df hf hf1 d s_D hsP v hp hh₀ hmin (n + 1) hv
  linarith

/-- **One-step quasi-Fejér KL inequality** at any global minimizer `(Qstar, hstar)`. -/
theorem ramKlStar_quasi_fejer_step {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hdiff : DifferentiableOn ℝ f (Set.Ioi 0)) (d : X → X → ℝ) (s_D : ℝ) {s_P : ℝ}
    (hsP : 0 ≤ s_P) (v : PMF X → X → ℝ) {p_X h₀ : PMF X} (hp : ∀ x, p_X x ≠ 0)
    (hh₀ : ∀ y, h₀ y ≠ 0) {Qstar : DiscreteChannel X X}
    (hfin : ENNReal.ofReal s_P * pmfFDiv f p_X (channelOutputPMF p_X Qstar) ≠ ⊤)
    (hmin : ∀ (Q : DiscreteChannel X X) (h : PMF X),
      rdpfDoubleObj d f p_X 0 0 s_D s_P Qstar (channelOutputPMF p_X Qstar) ≤
        rdpfDoubleObj d f p_X 0 0 s_D s_P Q h) (n : ℕ)
    (hv : ∀ y, 0 < v (ramMarginalSeq d f p_X s_D s_P v h₀ (n + 1)) y) :
    ramKlStar d f p_X s_D s_P v h₀ Qstar (n + 1) ≤ ramKlStar d f p_X s_D s_P v h₀ Qstar n +
      s_P * pmfFDivBregman f p_X (ramMarginalSeq d f p_X s_D s_P v h₀ (n + 2))
        (v (ramMarginalSeq d f p_X s_D s_P v h₀ (n + 1))) := by
  simpa only [ramKlStarWith_deriv, pmfFDivBregmanWith_deriv, ramMarginalSeqWith_deriv] using
    ramKlStarWith_quasi_fejer_step hf hf1 (isConvexSubgradOn_deriv hf hdiff) d s_D hsP v hp hh₀
      hfin hmin n hv

/-- **Subgradient-parameterized quasi-Fejér telescoping sum bound** (`main.tex` lines 1108–1116,
without differentiability of `f`). -/
theorem sum_ramWSeqWith_sub_le {f df : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hdf : IsConvexSubgradOn f df (Set.Ioi 0)) (d : X → X → ℝ) (s_D : ℝ) {s_P : ℝ}
    (hsP : 0 ≤ s_P) (v : PMF X → X → ℝ) {p_X h₀ : PMF X} (hp : ∀ x, p_X x ≠ 0)
    (hh₀ : ∀ y, h₀ y ≠ 0) {Qstar : DiscreteChannel X X}
    (hfin : ENNReal.ofReal s_P * pmfFDiv f p_X (channelOutputPMF p_X Qstar) ≠ ⊤) (N : ℕ)
    (hv : ∀ k y, 0 < v (ramMarginalSeqWith d f df p_X s_D s_P v h₀ (k + 1)) y) :
    let Vstar := rdpfDoubleObjReal d f p_X 0 0 s_D s_P Qstar (channelOutputPMF p_X Qstar)
    ∑ k ∈ Finset.range N, (ramWSeqWith d f df p_X s_D s_P v h₀ (k + 1) - Vstar) ≤
      ramKlStarWith d f df p_X s_D s_P v h₀ Qstar 0 +
        ∑ k ∈ Finset.range N, s_P * pmfFDivBregmanWith f df p_X
          (ramMarginalSeqWith d f df p_X s_D s_P v h₀ (k + 2))
          (v (ramMarginalSeqWith d f df p_X s_D s_P v h₀ (k + 1))) := by
  intro Vstar
  have hsum : ∑ k ∈ Finset.range N, (ramWSeqWith d f df p_X s_D s_P v h₀ (k + 1) - Vstar) ≤
      ∑ k ∈ Finset.range N,
        ((ramKlStarWith d f df p_X s_D s_P v h₀ Qstar k -
            ramKlStarWith d f df p_X s_D s_P v h₀ Qstar (k + 1)) +
          s_P * pmfFDivBregmanWith f df p_X (ramMarginalSeqWith d f df p_X s_D s_P v h₀ (k + 2))
            (v (ramMarginalSeqWith d f df p_X s_D s_P v h₀ (k + 1)))) :=
    Finset.sum_le_sum fun k _ ↦
      ram_one_step_drop_bregman_with hf hf1 hdf d s_D hsP v hp hh₀ hfin k (hv k)
  rw [Finset.sum_add_distrib,
    Finset.sum_range_sub' (fun k ↦ ramKlStarWith d f df p_X s_D s_P v h₀ Qstar k) N] at hsum
  linarith [ramKlStarWith_nonneg d f df p_X s_D s_P v h₀ Qstar N]

/-- **Quasi-Fejér telescoping sum bound** (`main.tex` lines 1108–1116). -/
theorem sum_ramWSeq_sub_le {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hdiff : DifferentiableOn ℝ f (Set.Ioi 0)) (d : X → X → ℝ) (s_D : ℝ) {s_P : ℝ}
    (hsP : 0 ≤ s_P) (v : PMF X → X → ℝ) {p_X h₀ : PMF X} (hp : ∀ x, p_X x ≠ 0)
    (hh₀ : ∀ y, h₀ y ≠ 0) {Qstar : DiscreteChannel X X}
    (hfin : ENNReal.ofReal s_P * pmfFDiv f p_X (channelOutputPMF p_X Qstar) ≠ ⊤) (N : ℕ)
    (hv : ∀ k y, 0 < v (ramMarginalSeq d f p_X s_D s_P v h₀ (k + 1)) y) :
    let Vstar := rdpfDoubleObjReal d f p_X 0 0 s_D s_P Qstar (channelOutputPMF p_X Qstar)
    ∑ k ∈ Finset.range N, (ramWSeq d f p_X s_D s_P v h₀ (k + 1) - Vstar) ≤
      ramKlStar d f p_X s_D s_P v h₀ Qstar 0 +
        ∑ k ∈ Finset.range N, s_P * pmfFDivBregman f p_X
          (ramMarginalSeq d f p_X s_D s_P v h₀ (k + 2))
          (v (ramMarginalSeq d f p_X s_D s_P v h₀ (k + 1))) := by
  simpa only [ramWSeqWith_deriv, ramKlStarWith_deriv, pmfFDivBregmanWith_deriv,
    ramMarginalSeqWith_deriv] using
    sum_ramWSeqWith_sub_le hf hf1 (isConvexSubgradOn_deriv hf hdiff) d s_D hsP v hp hh₀ hfin N hv

/-- **Convergence of `ramWSeqWith` to $V^*$** when the subgradient Bregman approximation errors
are summable (without differentiability of `f`). -/
theorem tendsto_ramWSeqWith {f df : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hdf : IsConvexSubgradOn f df (Set.Ioi 0)) (d : X → X → ℝ) (s_D : ℝ) {s_P : ℝ}
    (hsP : 0 ≤ s_P) (v : PMF X → X → ℝ) {p_X h₀ : PMF X} (hp : ∀ x, p_X x ≠ 0)
    (hh₀ : ∀ y, h₀ y ≠ 0) {Qstar : DiscreteChannel X X}
    (hfin : ENNReal.ofReal s_P * pmfFDiv f p_X (channelOutputPMF p_X Qstar) ≠ ⊤)
    (hmin : ∀ (Q : DiscreteChannel X X) (h : PMF X),
      rdpfDoubleObj d f p_X 0 0 s_D s_P Qstar (channelOutputPMF p_X Qstar) ≤
        rdpfDoubleObj d f p_X 0 0 s_D s_P Q h)
    (hv : ∀ n y, 0 < v (ramMarginalSeqWith d f df p_X s_D s_P v h₀ n) y)
    (hsum : Summable (fun n ↦ s_P * pmfFDivBregmanWith f df p_X
      (ramMarginalSeqWith d f df p_X s_D s_P v h₀ (n + 1))
      (v (ramMarginalSeqWith d f df p_X s_D s_P v h₀ n)))) :
    Tendsto (ramWSeqWith d f df p_X s_D s_P v h₀) atTop
      (𝓝 (rdpfDoubleObjReal d f p_X 0 0 s_D s_P Qstar (channelOutputPMF p_X Qstar))) := by
  set Vstar := rdpfDoubleObjReal d f p_X 0 0 s_D s_P Qstar (channelOutputPMF p_X Qstar)
  let ε (k : ℕ) : ℝ := s_P * pmfFDivBregmanWith f df p_X
    (ramMarginalSeqWith d f df p_X s_D s_P v h₀ (k + 2))
    (v (ramMarginalSeqWith d f df p_X s_D s_P v h₀ (k + 1)))
  have hε_sum : Summable ε := (summable_nat_add_iff 1).mpr hsum
  have hzero :
      Tendsto (fun k ↦ ramWSeqWith d f df p_X s_D s_P v h₀ (k + 1) - Vstar) atTop (𝓝 0) :=
    (summable_of_sum_range_le
      (fun k ↦ sub_nonneg.mpr
        (doubleObj_le_ramWSeqWith df hf hf1 d s_D hsP v hp hh₀ hmin (k + 1) (hv (k + 1))))
      fun N ↦ (sum_ramWSeqWith_sub_le hf hf1 hdf d s_D hsP v hp hh₀ hfin N
        (fun k ↦ hv (k + 1))).trans (add_le_add le_rfl
          (hε_sum.sum_le_tsum (Finset.range N) fun k _ ↦ mul_nonneg hsP
            (pmfFDivBregmanWith_nonneg_of_forall_ne_zero hf hf1 hdf hp
              (ramMarginalSeqWith_pos d f df p_X s_D s_P v hh₀ (k + 2))
              (hv (k + 1)))))).tendsto_atTop_zero
  have hsucc :
      Tendsto (fun k ↦ ramWSeqWith d f df p_X s_D s_P v h₀ (k + 1)) atTop (𝓝 Vstar) := by
    have ht := (hzero.add (tendsto_const_nhds (x := Vstar))).congr fun k ↦ sub_add_cancel _ Vstar
    rwa [zero_add] at ht
  exact (tendsto_add_atTop_iff_nat 1).mp hsucc

/-- **Convergence of `ramWSeq` to $V^*$** when the Bregman approximation errors are summable. -/
theorem tendsto_ramWSeq {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hdiff : DifferentiableOn ℝ f (Set.Ioi 0)) (d : X → X → ℝ) (s_D : ℝ) {s_P : ℝ}
    (hsP : 0 ≤ s_P) (v : PMF X → X → ℝ) {p_X h₀ : PMF X} (hp : ∀ x, p_X x ≠ 0)
    (hh₀ : ∀ y, h₀ y ≠ 0) {Qstar : DiscreteChannel X X}
    (hfin : ENNReal.ofReal s_P * pmfFDiv f p_X (channelOutputPMF p_X Qstar) ≠ ⊤)
    (hmin : ∀ (Q : DiscreteChannel X X) (h : PMF X),
      rdpfDoubleObj d f p_X 0 0 s_D s_P Qstar (channelOutputPMF p_X Qstar) ≤
        rdpfDoubleObj d f p_X 0 0 s_D s_P Q h)
    (hv : ∀ n y, 0 < v (ramMarginalSeq d f p_X s_D s_P v h₀ n) y)
    (hsum : Summable (fun n ↦ s_P * pmfFDivBregman f p_X
      (ramMarginalSeq d f p_X s_D s_P v h₀ (n + 1))
      (v (ramMarginalSeq d f p_X s_D s_P v h₀ n)))) :
    Tendsto (ramWSeq d f p_X s_D s_P v h₀) atTop
      (𝓝 (rdpfDoubleObjReal d f p_X 0 0 s_D s_P Qstar (channelOutputPMF p_X Qstar))) := by
  simpa only [ramWSeqWith_deriv] using
    tendsto_ramWSeqWith hf hf1 (isConvexSubgradOn_deriv hf hdiff) d s_D hsP v hp hh₀ hfin hmin hv
      (by simpa only [pmfFDivBregmanWith_deriv, ramMarginalSeqWith_deriv] using hsum)

end RAMQuasiFejer

end Papers.arxiv_2408_15015
end
