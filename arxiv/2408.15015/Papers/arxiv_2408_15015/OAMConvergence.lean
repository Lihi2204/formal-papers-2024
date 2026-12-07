module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Serra, Photios A. Stavrou, Marios
   Kountouris, "Alternating Minimization Schemes for Computing Rate-Distortion-Perception
   Functions With f -Divergence Perception Constraints", arXiv:2408.15015v2,
   https://arxiv.org/abs/2408.15015v1, DOI: https://doi.org/10.1109/tit.2025.3604602. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15015.StoppingBounds

import Mathlib.Basic.Real.Basic
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Convergence of the Optimal Alternating Minimization (OAM) Scheme

Full convergence theory for the Optimal Alternating Minimization (OAM) algorithm
(`\label{th:OAM}`, `main.tex` lines 358–364 and Appendix `\label{proof: BA Convergence}`,
lines 931–1020), establishing:
1. Monotone descent of the primal/dual Lyapunov functionals $V[h^{(n)}] = W[h^{(n)}] \ge
   \dots \ge V[h^{(n+1)}]$ with exact KL marginal gap.
2. One-step Fejér-Bregman KL descent relative to any channel $Q^*$ with marginal $h^*$,
   telescoping sums $\sum_{k=1}^N (W[h^{(k)}] - V^*) \le D_{\mathrm{KL}}(p_X Q^* \Vert
   p_X Q^{(1)})$, and convergence $W[h^{(n)}] = V[h^{(n)}] \to V^*$.
3. Compactness extraction of an optimal cluster point $(Q_\infty, h_\infty)$, cluster-point
   Fejér monotonicity, finite-alphabet Pinsker's inequality, and full-sequence convergence
   $Q^{(n)} \to Q_\infty$, $h^{(n)} \to h_\infty$, $D(Q^{(n)}) \to D_s$, $P(Q^{(n)}) \to P_s$,
   and $I(p_X, Q^{(n)}) \to R(D_s, P_s)$.

## Main declarations
* `oamMarginalSeq`, `oamChannelSeq`, `oamVFunctional`, `oamWFunctional`, `oamMarginalSeq_pos`,
  `oamChannelSeq_pos`, `channelOutputPMF_oamChannelSeq`, `oamVFunctional_eq_oamWFunctional`,
  `oamVFunctional_sub_mid_eq`, `oam_monotone_descent`.
* `channelJointKL`, `oam_fejer_bregman_step`, `oam_fejer_kl_le`,
  `oamJointKL_antitone_of_minimizer`, `sum_oamWFunctional_sub_le`, `tendsto_oamWFunctional`,
  `tendsto_oamVFunctional`.
* `pmf_sum_abs_sq_le_two_mul_klDiv`, `pmf_sum_abs_sq_le_two_mul_klDiv_toReal`,
  `channelJointPMF_sum_abs_sq_le_two_mul_channelJointKL`, `tendsto_pmfFDiv_of_tendsto`,
  `pmfFDiv_ne_top_of_fRecessionSlope_ne_top`.
* `oam_full_convergence`, `th_OAM`.

## Source correspondence (`main.tex`)
* `\label{th:OAM}` (`lines 358–364`): `oamMarginalSeq`, `oamChannelSeq`,
  `oam_full_convergence`, and `th_OAM`.
* `\label{proof: BA Convergence}`, `\label{eq: V}`, `\label{eq: W}`, `\label{eq: tmp1}`,
  `\label{eq: utility_derivation_1}`, `\label{tmp2}` (`lines 931–1020`): `oamVFunctional`,
  `oamWFunctional`, `oam_monotone_descent`, `oam_fejer_bregman_step`, `oam_fejer_kl_le`,
  `sum_oamWFunctional_sub_le`, and `tendsto_oamWFunctional`. -/

public section
noncomputable section

namespace Papers.arxiv_2408_15015

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. OAM Iterates, Functionals, and Monotone Descent -/

section OAMIterates
variable {X : Type*} [Fintype X]

/-- OAM output-marginal sequence $n \mapsto h^{(n)} : \mathrm{PMF}\,X$ starting at `h₀` and
iterating `oamNextMarginal`. -/
def oamMarginalSeq (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h₀ : PMF X) : ℕ → PMF X :=
  Nat.rec h₀ (fun _ prev ↦ oamNextMarginal d f p_X s_D s_P prev)

/-- Definitional unfolding of `oamMarginalSeq`. -/
theorem oamMarginalSeq_def (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h₀ : PMF X) :
    oamMarginalSeq d f p_X s_D s_P h₀ =
      Nat.rec h₀ (fun _ prev ↦ oamNextMarginal d f p_X s_D s_P prev) := by rfl

/-- Initial iterate of `oamMarginalSeq` is `h₀`. -/
@[simp, grind =]
theorem oamMarginalSeq_zero (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h₀ : PMF X) : oamMarginalSeq d f p_X s_D s_P h₀ 0 = h₀ := by rfl

/-- Recursive step of `oamMarginalSeq`. -/
@[simp, grind =]
theorem oamMarginalSeq_succ (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h₀ : PMF X) (n : ℕ) :
    oamMarginalSeq d f p_X s_D s_P h₀ (n + 1) =
      oamNextMarginal d f p_X s_D s_P (oamMarginalSeq d f p_X s_D s_P h₀ n) := by rfl

/-- OAM channel sequence $n \mapsto Q[h^{(n)}] = Q^{(n+1)}$. -/
def oamChannelSeq (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h₀ : PMF X) (n : ℕ) : DiscreteChannel X X :=
  oamNextChannel d f p_X s_D s_P (oamMarginalSeq d f p_X s_D s_P h₀ n)

/-- Definitional unfolding of `oamChannelSeq`. -/
theorem oamChannelSeq_def (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h₀ : PMF X) :
    oamChannelSeq d f p_X s_D s_P h₀ = fun n ↦
      oamNextChannel d f p_X s_D s_P (oamMarginalSeq d f p_X s_D s_P h₀ n) := by rfl

/-- Evaluation of `oamChannelSeq` at index `n`. -/
@[simp, grind =]
theorem oamChannelSeq_apply (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h₀ : PMF X) (n : ℕ) :
    oamChannelSeq d f p_X s_D s_P h₀ n =
      oamNextChannel d f p_X s_D s_P (oamMarginalSeq d f p_X s_D s_P h₀ n) := by rfl

/-- `oamChannelSeq ... n` equals `rdpfTiltedChannel` with prior `h^{(n)}` and target marginal
`h^{(n+1)}`. -/
theorem oamChannelSeq_eq_tilted (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h₀ : PMF X) (n : ℕ) :
    oamChannelSeq d f p_X s_D s_P h₀ n =
      rdpfTiltedChannel d f p_X s_D s_P (oamMarginalSeq d f p_X s_D s_P h₀ n)
        (fun y ↦ (oamMarginalSeq d f p_X s_D s_P h₀ (n + 1) y).toReal) := by
  rw [oamChannelSeq_apply, oamNextChannel_def, oamMarginalSeq_succ]

/-- Dual OAM Lyapunov functional $W[h^{(n)}]$ (`\label{eq: W}`, `main.tex` line 938). -/
def oamWFunctional (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h₀ : PMF X) (n : ℕ) : ℝ :=
  rdpfDualObjReal d f p_X 0 0 s_D s_P (oamMarginalSeq d f p_X s_D s_P h₀ n)

/-- Definitional unfolding of `oamWFunctional`. -/
theorem oamWFunctional_def (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h₀ : PMF X) :
    oamWFunctional d f p_X s_D s_P h₀ = fun n ↦
      rdpfDualObjReal d f p_X 0 0 s_D s_P (oamMarginalSeq d f p_X s_D s_P h₀ n) := by rfl

/-- Evaluation of `oamWFunctional` at index `n`. -/
@[simp, grind =]
theorem oamWFunctional_apply (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h₀ : PMF X) (n : ℕ) :
    oamWFunctional d f p_X s_D s_P h₀ n =
      rdpfDualObjReal d f p_X 0 0 s_D s_P (oamMarginalSeq d f p_X s_D s_P h₀ n) := by rfl

end OAMIterates

section OAMVDef
variable {X : Type*} [Fintype X] [MeasurableSpace X]

/-- Primal OAM Lyapunov functional $V[h^{(n)}]$ (`\label{eq: V}`, `main.tex` line 936). -/
def oamVFunctional (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h₀ : PMF X) (n : ℕ) : ℝ :=
  rdpfDoubleObjReal d f p_X 0 0 s_D s_P
    (oamChannelSeq d f p_X s_D s_P h₀ n) (oamMarginalSeq d f p_X s_D s_P h₀ n)

/-- Definitional unfolding of `oamVFunctional`. -/
theorem oamVFunctional_def (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h₀ : PMF X) :
    oamVFunctional d f p_X s_D s_P h₀ = fun n ↦
      rdpfDoubleObjReal d f p_X 0 0 s_D s_P
        (oamChannelSeq d f p_X s_D s_P h₀ n) (oamMarginalSeq d f p_X s_D s_P h₀ n) := by rfl

/-- Evaluation of `oamVFunctional` at index `n`. -/
@[simp, grind =]
theorem oamVFunctional_apply (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h₀ : PMF X) (n : ℕ) :
    oamVFunctional d f p_X s_D s_P h₀ n =
      rdpfDoubleObjReal d f p_X 0 0 s_D s_P
        (oamChannelSeq d f p_X s_D s_P h₀ n) (oamMarginalSeq d f p_X s_D s_P h₀ n) := by rfl

end OAMVDef

section OAMDescent
variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Every OAM marginal iterate `oamMarginalSeq ... n` has strictly positive entries. -/
theorem oamMarginalSeq_pos {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hdiff : DifferentiableOn ℝ f (Set.Ioi 0)) (d : X → X → ℝ) (s_D : ℝ) {s_P : ℝ}
    (hsP : 0 ≤ s_P) {p_X h₀ : PMF X} (hp : ∀ x, p_X x ≠ 0) (hh₀ : ∀ y, h₀ y ≠ 0) :
    ∀ n y, oamMarginalSeq d f p_X s_D s_P h₀ n y ≠ 0 := by
  intro n; induction n with
  | zero => simpa using hh₀
  | succ k ih =>
    intro y
    rw [oamMarginalSeq_succ]
    exact (oamNextMarginal_spec hf hf1 hdiff d (s_D := s_D) hsP hp ih).2.2.1 y

/-- Every OAM channel iterate `oamChannelSeq ... n` has strictly positive transition
probabilities. -/
theorem oamChannelSeq_pos {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hdiff : DifferentiableOn ℝ f (Set.Ioi 0)) (d : X → X → ℝ) (s_D : ℝ) {s_P : ℝ}
    (hsP : 0 ≤ s_P) {p_X h₀ : PMF X} (hp : ∀ x, p_X x ≠ 0) (hh₀ : ∀ y, h₀ y ≠ 0) :
    ∀ n x y, oamChannelSeq d f p_X s_D s_P h₀ n x y ≠ 0 := by
  intro n x y
  rw [oamChannelSeq_apply]
  exact (oamNextMarginal_spec hf hf1 hdiff d (s_D := s_D) hsP hp
    (oamMarginalSeq_pos hf hf1 hdiff d s_D hsP hp hh₀ n)).2.2.2 x y

/-- Output marginal of `oamChannelSeq ... n` equals `oamMarginalSeq ... (n + 1)`. -/
theorem channelOutputPMF_oamChannelSeq {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hdiff : DifferentiableOn ℝ f (Set.Ioi 0)) (d : X → X → ℝ) (s_D : ℝ) {s_P : ℝ}
    (hsP : 0 ≤ s_P) {p_X h₀ : PMF X} (hp : ∀ x, p_X x ≠ 0) (hh₀ : ∀ y, h₀ y ≠ 0) (n : ℕ) :
    channelOutputPMF p_X (oamChannelSeq d f p_X s_D s_P h₀ n) =
      oamMarginalSeq d f p_X s_D s_P h₀ (n + 1) := by
  rw [oamChannelSeq_apply, oamMarginalSeq_succ]
  exact (oamNextMarginal_spec hf hf1 hdiff d (s_D := s_D) hsP hp
    (oamMarginalSeq_pos hf hf1 hdiff d s_D hsP hp hh₀ n)).2.1

/-- Implicit tilted-marginal fixed-point equation at step `n`. -/
theorem oamMarginalSeq_fixedPoint {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hdiff : DifferentiableOn ℝ f (Set.Ioi 0)) (d : X → X → ℝ) (s_D : ℝ) {s_P : ℝ}
    (hsP : 0 ≤ s_P) {p_X h₀ : PMF X} (hp : ∀ x, p_X x ≠ 0) (hh₀ : ∀ y, h₀ y ≠ 0) (n : ℕ) :
    oamMarginalSeq d f p_X s_D s_P h₀ (n + 1) =
      rdpfTiltedMarginal d f p_X s_D s_P (oamMarginalSeq d f p_X s_D s_P h₀ n)
        (fun y ↦ (oamMarginalSeq d f p_X s_D s_P h₀ (n + 1) y).toReal) := by
  rw [oamMarginalSeq_succ]
  exact (oamNextMarginal_spec hf hf1 hdiff d (s_D := s_D) hsP hp
    (oamMarginalSeq_pos hf hf1 hdiff d s_D hsP hp hh₀ n)).1

/-- Dual equality $V[h^{(n)}] = W[h^{(n)}]$ at every OAM iteration. -/
theorem oamVFunctional_eq_oamWFunctional {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hdiff : DifferentiableOn ℝ f (Set.Ioi 0)) (d : X → X → ℝ) (s_D : ℝ)
    {s_P : ℝ} (hsP : 0 ≤ s_P) {p_X h₀ : PMF X} (hp : ∀ x, p_X x ≠ 0)
    (hh₀ : ∀ y, h₀ y ≠ 0) (n : ℕ) :
    oamVFunctional d f p_X s_D s_P h₀ n = oamWFunctional d f p_X s_D s_P h₀ n := by
  rw [oamVFunctional_apply, oamWFunctional_apply, oamChannelSeq_apply]
  exact rdpfDoubleObjReal_oamNextChannel_eq hf hf1 hdiff d 0 0 hsP hp
    (oamMarginalSeq_pos hf hf1 hdiff d s_D hsP hp hh₀ n)

/-- Exact marginal-projection gap $V[h^{(n)}] - \mathrm{rdpfDoubleObjReal}(Q^{(n+1)}, h^{(n+1)})
= D_{\mathrm{KL}}(h^{(n+1)} \Vert h^{(n)})$. -/
theorem oamVFunctional_sub_mid_eq {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hdiff : DifferentiableOn ℝ f (Set.Ioi 0)) (d : X → X → ℝ) (s_D : ℝ)
    {s_P : ℝ} (hsP : 0 ≤ s_P) {p_X h₀ : PMF X} (hp : ∀ x, p_X x ≠ 0)
    (hh₀ : ∀ y, h₀ y ≠ 0) (n : ℕ) :
    oamVFunctional d f p_X s_D s_P h₀ n -
        rdpfDoubleObjReal d f p_X 0 0 s_D s_P
          (oamChannelSeq d f p_X s_D s_P h₀ n) (oamMarginalSeq d f p_X s_D s_P h₀ (n + 1)) =
      (klDiv (oamMarginalSeq d f p_X s_D s_P h₀ (n + 1)).toMeasure
        (oamMarginalSeq d f p_X s_D s_P h₀ n).toMeasure).toReal := by
  set Qn := oamChannelSeq d f p_X s_D s_P h₀ n
  set hn := oamMarginalSeq d f p_X s_D s_P h₀ n
  set hn1 := oamMarginalSeq d f p_X s_D s_P h₀ (n + 1)
  have hmarg : channelOutputPMF p_X Qn = hn1 :=
    channelOutputPMF_oamChannelSeq hf hf1 hdiff d s_D hsP hp hh₀ n
  have hhn_pos : ∀ y, hn y ≠ 0 := oamMarginalSeq_pos hf hf1 hdiff d s_D hsP hp hh₀ n
  have hkl_ne : klDiv hn1.toMeasure hn.toMeasure ≠ ⊤ :=
    klDiv_ne_top (TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero fun y ↦ by
      rw [hn.toMeasure_apply_singleton y (measurableSet_singleton y)]; exact hhn_pos y)
      Integrable.of_finite
  have hgold := channelKL_eq_channelMutualInfoENN_add_klDiv p_X Qn hn
  rw [hmarg] at hgold
  have hkl_hn : (channelKL p_X Qn hn).toReal =
      (channelMutualInfoENN p_X Qn).toReal + (klDiv hn1.toMeasure hn.toMeasure).toReal := by
    rw [hgold, ENNReal.toReal_add (channelMutualInfoENN_ne_top p_X Qn) hkl_ne]
  have hkl_hn1 : (channelKL p_X Qn hn1).toReal = (channelMutualInfoENN p_X Qn).toReal := by
    rw [← hmarg, ← channelMutualInfoENN_eq_channelKL_outputPMF]
  rw [oamVFunctional_apply, rdpfDoubleObjReal_def, rdpfDoubleObjReal_def, hkl_hn, hkl_hn1]
  ring

/-- **Monotone descent of OAM** (`main.tex` line 944):
$V[h^{(n+1)}] \le \mathrm{rdpfDoubleObjReal}(Q^{(n+1)}, h^{(n+1)}) \le W[h^{(n)}] = V[h^{(n)}]$,
and both `oamVFunctional` and `oamWFunctional` are antitone. -/
theorem oam_monotone_descent {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hdiff : DifferentiableOn ℝ f (Set.Ioi 0)) (d : X → X → ℝ) (s_D : ℝ) {s_P : ℝ}
    (hsP : 0 ≤ s_P) {p_X h₀ : PMF X} (hp : ∀ x, p_X x ≠ 0) (hh₀ : ∀ y, h₀ y ≠ 0) :
    (∀ n, oamVFunctional d f p_X s_D s_P h₀ (n + 1) ≤
        rdpfDoubleObjReal d f p_X 0 0 s_D s_P
          (oamChannelSeq d f p_X s_D s_P h₀ n)
          (oamMarginalSeq d f p_X s_D s_P h₀ (n + 1))) ∧
      (∀ n, rdpfDoubleObjReal d f p_X 0 0 s_D s_P
          (oamChannelSeq d f p_X s_D s_P h₀ n)
          (oamMarginalSeq d f p_X s_D s_P h₀ (n + 1)) ≤
        oamWFunctional d f p_X s_D s_P h₀ n) ∧
      (∀ n, oamWFunctional d f p_X s_D s_P h₀ n = oamVFunctional d f p_X s_D s_P h₀ n) ∧
      Antitone (oamVFunctional d f p_X s_D s_P h₀) ∧
      Antitone (oamWFunctional d f p_X s_D s_P h₀) := by
  have h1 : ∀ n, oamVFunctional d f p_X s_D s_P h₀ (n + 1) ≤
      rdpfDoubleObjReal d f p_X 0 0 s_D s_P
        (oamChannelSeq d f p_X s_D s_P h₀ n) (oamMarginalSeq d f p_X s_D s_P h₀ (n + 1)) := by
    intro n
    set Qn := oamChannelSeq d f p_X s_D s_P h₀ n
    set Qn1 := oamChannelSeq d f p_X s_D s_P h₀ (n + 1)
    set hn1 := oamMarginalSeq d f p_X s_D s_P h₀ (n + 1)
    have hhn1_pos : ∀ y, hn1 y ≠ 0 := oamMarginalSeq_pos hf hf1 hdiff d s_D hsP hp hh₀ (n + 1)
    have hhn2_pos : ∀ y, channelOutputPMF p_X Qn1 y ≠ 0 := by
      rw [channelOutputPMF_oamChannelSeq hf hf1 hdiff d s_D hsP hp hh₀ (n + 1)]
      exact oamMarginalSeq_pos hf hf1 hdiff d s_D hsP hp hh₀ (n + 2)
    have hm1 : channelOutputPMF p_X Qn = hn1 :=
      channelOutputPMF_oamChannelSeq hf hf1 hdiff d s_D hsP hp hh₀ n
    have hfin1 : ENNReal.ofReal s_P * pmfFDiv f p_X (channelOutputPMF p_X Qn1) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (pmfFDivReal_eq_sum_of_forall_ne_zero hf hf1 hp hhn2_pos).1
    have hfin0 : ENNReal.ofReal s_P * pmfFDiv f p_X (channelOutputPMF p_X Qn) ≠ ⊤ :=
      hm1 ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (pmfFDivReal_eq_sum_of_forall_ne_zero hf hf1 hp hhn1_pos).1
    have hle := (rdpfDoubleObj_oamNextChannel_le hf hf1 hdiff d 0 0 (s_D := s_D) hsP hp
      hhn1_pos Qn).1
    rw [← oamChannelSeq_apply] at hle
    rw [rdpfDoubleObj_eq_coe d f p_X 0 0 hsP (channelKL_ne_top fun _ _ _ _ ↦ hhn1_pos _) hfin1,
      rdpfDoubleObj_eq_coe d f p_X 0 0 hsP (channelKL_ne_top fun _ _ _ _ ↦ hhn1_pos _) hfin0,
      EReal.coe_le_coe_iff] at hle
    rwa [oamVFunctional_apply]
  have h2 : ∀ n, rdpfDoubleObjReal d f p_X 0 0 s_D s_P
      (oamChannelSeq d f p_X s_D s_P h₀ n) (oamMarginalSeq d f p_X s_D s_P h₀ (n + 1)) ≤
      oamWFunctional d f p_X s_D s_P h₀ n := by
    intro n
    have hgap := oamVFunctional_sub_mid_eq hf hf1 hdiff d s_D hsP hp hh₀ n
    have hveq := oamVFunctional_eq_oamWFunctional hf hf1 hdiff d s_D hsP hp hh₀ n
    have hnn : 0 ≤ (klDiv (oamMarginalSeq d f p_X s_D s_P h₀ (n + 1)).toMeasure
        (oamMarginalSeq d f p_X s_D s_P h₀ n).toMeasure).toReal := ENNReal.toReal_nonneg
    linarith
  have h3 : ∀ n, oamWFunctional d f p_X s_D s_P h₀ n = oamVFunctional d f p_X s_D s_P h₀ n :=
    fun n ↦ (oamVFunctional_eq_oamWFunctional hf hf1 hdiff d s_D hsP hp hh₀ n).symm
  have hantiV : Antitone (oamVFunctional d f p_X s_D s_P h₀) :=
    antitone_nat_of_succ_le fun n ↦ (h1 n).trans ((h2 n).trans_eq (h3 n))
  have hantiW : Antitone (oamWFunctional d f p_X s_D s_P h₀) := by
    intro m n hmn; rw [h3 m, h3 n]; exact hantiV hmn
  exact ⟨h1, h2, h3, hantiV, hantiW⟩

end OAMDescent

/-! ### 2. Fejér–Bregman KL Descent and Telescoping Sums -/

section ChannelJointKLMeasurable
variable {X : Type*} [MeasurableSpace X]

/-- Real-valued joint channel KL divergence
$D_{\mathrm{KL}}(p_X Q_1 \Vert p_X Q_2)_{\mathbb{R}}$. -/
def channelJointKL (p_X : PMF X) (Q₁ Q₂ : DiscreteChannel X X) : ℝ :=
  (klDiv (channelJointPMF p_X Q₁).toMeasure (channelJointPMF p_X Q₂).toMeasure).toReal

/-- Definitional unfolding of `channelJointKL`. -/
theorem channelJointKL_def (p_X : PMF X) (Q₁ Q₂ : DiscreteChannel X X) :
    channelJointKL p_X Q₁ Q₂ =
      (klDiv (channelJointPMF p_X Q₁).toMeasure (channelJointPMF p_X Q₂).toMeasure).toReal := by
  rfl

/-- `channelJointKL` is always nonnegative. -/
theorem channelJointKL_nonneg (p_X : PMF X) (Q₁ Q₂ : DiscreteChannel X X) :
    0 ≤ channelJointKL p_X Q₁ Q₂ := ENNReal.toReal_nonneg

end ChannelJointKLMeasurable

section FejerKL
variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Joint channel KL finiteness and finite-sum expansion when `Q₂` has strictly positive
entries. -/
theorem channelJointKL_ne_top_and_eq_sum (p_X : PMF X) (Q₁ : DiscreteChannel X X)
    {Q₂ : DiscreteChannel X X} (hQ₂ : ∀ x y, Q₂ x y ≠ 0) :
    klDiv (channelJointPMF p_X Q₁).toMeasure (channelJointPMF p_X Q₂).toMeasure ≠ ⊤ ∧
      channelJointKL p_X Q₁ Q₂ = ∑ x : X, ∑ y : X,
        (p_X x).toReal * (Q₁ x y).toReal * Real.log ((Q₁ x y).toReal / (Q₂ x y).toReal) := by
  set J₁ := channelJointPMF p_X Q₁
  set J₂ := channelJointPMF p_X Q₂
  set μ₁ := J₁.toMeasure
  set μ₂ := J₂.toMeasure
  have hac : μ₁ ≪ μ₂ := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
    rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton]
    refine Finset.sum_eq_zero fun z hz ↦ ?_
    have hμ₂0 : μ₂ {z} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr ((Set.toFinite s).mem_toFinset.mp hz)) hs
    rw [J₂.toMeasure_apply_singleton z (measurableSet_singleton z),
      channelJointPMF_apply_prod, mul_eq_zero] at hμ₂0
    have hp0 : p_X z.1 = 0 := hμ₂0.resolve_right (hQ₂ z.1 z.2)
    rw [J₁.toMeasure_apply_singleton z (measurableSet_singleton z),
      channelJointPMF_apply_prod, hp0, zero_mul]
  have hne : klDiv μ₁ μ₂ ≠ ⊤ := klDiv_ne_top hac Integrable.of_finite
  refine ⟨hne, ?_⟩
  rw [channelJointKL_def, toReal_klDiv_of_measure_eq hac (by simp),
    integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [smul_eq_mul]
  have hμ₁_real : μ₁.real {(x, y)} = (p_X x).toReal * (Q₁ x y).toReal := by
    rw [Measure.real, J₁.toMeasure_apply_singleton _ (measurableSet_singleton _),
      channelJointPMF_apply, ENNReal.toReal_mul]
  rw [hμ₁_real]
  by_cases hp0 : p_X x = 0; · simp [hp0]
  by_cases hQ₁0 : Q₁ x y = 0; · simp [hQ₁0]
  have hμ₂_ne : μ₂ {(x, y)} ≠ 0 := by
    rw [J₂.toMeasure_apply_singleton _ (measurableSet_singleton _), channelJointPMF_apply]
    exact mul_ne_zero hp0 (hQ₂ x y)
  have hμ₂_real : μ₂.real {(x, y)} = (p_X x).toReal * (Q₂ x y).toReal := by
    rw [Measure.real, J₂.toMeasure_apply_singleton _ (measurableSet_singleton _),
      channelJointPMF_apply, ENNReal.toReal_mul]
  rw [Measure.llr_eq_log_real_div_real_singleton μ₁ μ₂ (x, y) hμ₂_ne (measure_ne_top μ₂ _),
    hμ₁_real, hμ₂_real,
    mul_div_mul_left _ _ (ENNReal.toReal_pos hp0 (p_X.apply_ne_top x)).ne']

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
private lemma sum_log_channel_div_marginal_le_mutualInfo {p_X : PMF X} (hp : ∀ x, p_X x ≠ 0)
    (Qstar : DiscreteChannel X X) {Q : DiscreteChannel X X} (hQ : ∀ x y, Q x y ≠ 0)
    {h : PMF X} (hh : ∀ y, h y ≠ 0) (hmarg : channelOutputPMF p_X Q = h) :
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
      have hr_pos : 0 < r := div_pos (mul_pos hQ_pos hstar_pos) (mul_pos hh_pos hQs_pos)
      have hlog_sub : Real.log ((Q x y).toReal / (h y).toReal) -
          Real.log ((Qstar x y).toReal / (hstar y).toReal) = Real.log r := by
        rw [← Real.log_div (div_pos hQ_pos hh_pos).ne' (div_pos hQs_pos hstar_pos).ne']
        congr 1; dsimp [r]; field_simp [hh_pos.ne', hQs_pos.ne', hstar_pos.ne']
      have hmul := mul_le_mul_of_nonneg_left (hlog_sub.symm ▸ Real.log_le_sub_one_of_pos hr_pos)
        (mul_pos hp_pos hQs_pos).le
      have hrhs : (p_X x).toReal * (Qstar x y).toReal * (r - 1) =
          (p_X x).toReal * (Q x y).toReal * ((hstar y).toReal / (h y).toReal) -
            (p_X x).toReal * (Qstar x y).toReal := by
        dsimp [r]; field_simp [hh_pos.ne', hQs_pos.ne']
      linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun x _ ↦
    Finset.sum_le_sum (s := Finset.univ) fun y _ ↦ hpt x y
  simp_rw [Finset.sum_sub_distrib] at hsum
  have h1 : ∑ x : X, ∑ y : X,
      (p_X x).toReal * (Q x y).toReal * ((hstar y).toReal / (h y).toReal) = 1 := by
    rw [Finset.sum_comm]
    have hrow (y : X) : ∑ x : X, (p_X x).toReal * (Q x y).toReal *
        ((hstar y).toReal / (h y).toReal) = (hstar y).toReal := by
      rw [← Finset.sum_mul, ← toReal_channelOutputPMF_apply, hmarg]
      exact mul_div_cancel₀ _ (ENNReal.toReal_pos (hh y) (h.apply_ne_top y)).ne'
    rw [Finset.sum_congr rfl fun y _ ↦ hrow y, hstar.sum_toReal_eq_one]
  have h2 : ∑ x : X, ∑ y : X, (p_X x).toReal * (Qstar x y).toReal = 1 := by
    simp_rw [← Finset.mul_sum, (Qstar _).sum_toReal_eq_one, mul_one]; exact p_X.sum_toReal_eq_one
  linarith

/-- **One-step Fejér–Bregman KL descent identity/inequality** (`main.tex` lines 950–1010):
for any reference channel `Qstar` with `hstar = channelOutputPMF p_X Qstar`,
`W[h^{(n+1)}] - V(Q*, h*) + s_P * B_f(h* || h^{(n+2)}; p_X) ≤ KL(Q* || Q^{(n+1)}) -
KL(Q* || Q^{(n+2)})`. -/
theorem oam_fejer_bregman_step {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hdiff : DifferentiableOn ℝ f (Set.Ioi 0)) (d : X → X → ℝ) (s_D : ℝ) {s_P : ℝ}
    (hsP : 0 ≤ s_P) {p_X h₀ : PMF X} (hp : ∀ x, p_X x ≠ 0) (hh₀ : ∀ y, h₀ y ≠ 0)
    (Qstar : DiscreteChannel X X) (n : ℕ) :
    let hstar := channelOutputPMF p_X Qstar
    oamWFunctional d f p_X s_D s_P h₀ (n + 1) -
        rdpfDoubleObjReal d f p_X 0 0 s_D s_P Qstar hstar +
        s_P * pmfFDivBregman f p_X hstar
          (fun y ↦ (oamMarginalSeq d f p_X s_D s_P h₀ (n + 2) y).toReal) ≤
      channelJointKL p_X Qstar (oamChannelSeq d f p_X s_D s_P h₀ n) -
        channelJointKL p_X Qstar (oamChannelSeq d f p_X s_D s_P h₀ (n + 1)) := by
  intro hstar
  set Qn := oamChannelSeq d f p_X s_D s_P h₀ n
  set Qn1 := oamChannelSeq d f p_X s_D s_P h₀ (n + 1)
  set hn1 := oamMarginalSeq d f p_X s_D s_P h₀ (n + 1)
  set hn2 := oamMarginalSeq d f p_X s_D s_P h₀ (n + 2)
  set v : X → ℝ := fun y ↦ (hn2 y).toReal
  have hQn_pos := oamChannelSeq_pos hf hf1 hdiff d s_D hsP hp hh₀ n
  have hQn1_pos := oamChannelSeq_pos hf hf1 hdiff d s_D hsP hp hh₀ (n + 1)
  have hhn1_pos := oamMarginalSeq_pos hf hf1 hdiff d s_D hsP hp hh₀ (n + 1)
  have hhn2_pos := oamMarginalSeq_pos hf hf1 hdiff d s_D hsP hp hh₀ (n + 2)
  have hv_pos (y : X) : 0 < v y := ENNReal.toReal_pos (hhn2_pos y) (hn2.apply_ne_top y)
  have hmarg_n : channelOutputPMF p_X Qn = hn1 :=
    channelOutputPMF_oamChannelSeq hf hf1 hdiff d s_D hsP hp hh₀ n
  have hQn1_eq : Qn1 = rdpfTiltedChannel d f p_X s_D s_P hn1 v :=
    oamChannelSeq_eq_tilted d f p_X s_D s_P h₀ (n + 1)
  let Z (x : X) : ℝ := ∑ i : X, (hn1 i).toReal * rdpfTiltA d f p_X s_D s_P v x i
  have hZ_pos (x : X) : 0 < Z x := sum_pmf_mul_rdpfTiltA_pos d f p_X s_D s_P hn1 v x
  have hkl_n := (channelJointKL_ne_top_and_eq_sum p_X Qstar hQn_pos).2
  have hkl_n1 := (channelJointKL_ne_top_and_eq_sum p_X Qstar hQn1_pos).2
  have hkl_diff : channelJointKL p_X Qstar Qn1 - channelJointKL p_X Qstar Qn =
      (∑ x : X, ∑ y : X, (p_X x).toReal * (Qstar x y).toReal *
          Real.log ((Qn x y).toReal / (hn1 y).toReal)) -
        (∑ x : X, ∑ y : X, (p_X x).toReal * (Qstar x y).toReal *
          Real.log (rdpfTiltA d f p_X s_D s_P v x y)) +
        ∑ x : X, ∑ y : X, (p_X x).toReal * (Qstar x y).toReal * Real.log (Z x) := by
    rw [hkl_n1, hkl_n, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    dsimp [Qn, Qn1]
    by_cases hQs0 : Qstar x y = 0; · simp [hQs0]
    have hQs_pos := ENNReal.toReal_pos hQs0 ((Qstar x).apply_ne_top y)
    have hQnx := ENNReal.toReal_pos (hQn_pos x y) ((Qn x).apply_ne_top y)
    have hQn1x := ENNReal.toReal_pos (hQn1_pos x y) ((Qn1 x).apply_ne_top y)
    have hhn1x := ENNReal.toReal_pos (hhn1_pos y) (hn1.apply_ne_top y)
    have hAx := rdpfTiltA_pos d f p_X s_D s_P v x y
    have hZ := hZ_pos x
    have hQn1_ratio : (oamChannelSeq d f p_X s_D s_P h₀ (n + 1) x y).toReal =
        (hn1 y).toReal * rdpfTiltA d f p_X s_D s_P v x y / Z x := by
      change (Qn1 x y).toReal = _; rw [hQn1_eq, rdpfTiltedChannel_toReal]
    have hlog1 : Real.log ((Qstar x y).toReal /
            (oamChannelSeq d f p_X s_D s_P h₀ (n + 1) x y).toReal) -
          Real.log ((Qstar x y).toReal / (oamChannelSeq d f p_X s_D s_P h₀ n x y).toReal) =
        Real.log ((oamChannelSeq d f p_X s_D s_P h₀ n x y).toReal /
          (oamChannelSeq d f p_X s_D s_P h₀ (n + 1) x y).toReal) := by
      rw [← Real.log_div (div_pos hQs_pos hQn1x).ne' (div_pos hQs_pos hQnx).ne']
      congr 1; field_simp [hQs_pos.ne', hQnx.ne', hQn1x.ne']
    have hlog2 : Real.log ((oamChannelSeq d f p_X s_D s_P h₀ n x y).toReal /
          (oamChannelSeq d f p_X s_D s_P h₀ (n + 1) x y).toReal) =
        Real.log ((oamChannelSeq d f p_X s_D s_P h₀ n x y).toReal / (hn1 y).toReal) -
          Real.log (rdpfTiltA d f p_X s_D s_P v x y) + Real.log (Z x) := by
      rw [hQn1_ratio, Real.log_div hQnx.ne' (div_pos (mul_pos hhn1x hAx) hZ).ne',
        Real.log_div (mul_pos hhn1x hAx).ne' hZ.ne', Real.log_mul hhn1x.ne' hAx.ne',
        Real.log_div hQnx.ne' hhn1x.ne']
      ring
    rw [← mul_sub, hlog1, hlog2]; change _ = (p_X x).toReal * (Qstar x y).toReal *
      Real.log ((Qn x y).toReal / (hn1 y).toReal) - _ + _; ring
  have hS1 := sum_log_channel_div_marginal_le_mutualInfo hp Qstar hQn_pos hhn1_pos hmarg_n
  have hS2 : -(∑ x : X, ∑ y : X, (p_X x).toReal * (Qstar x y).toReal *
      Real.log (rdpfTiltA d f p_X s_D s_P v x y)) =
      s_D * expectedDistortion p_X Qstar d +
        s_P * ∑ y : X, (hstar y).toReal * fDivDualTilt f (p_X y).toReal (v y) := by
    have hpt (x y : X) : (p_X x).toReal * (Qstar x y).toReal *
          Real.log (rdpfTiltA d f p_X s_D s_P v x y) =
        -(p_X x).toReal * (Qstar x y).toReal * (s_D * d x y) -
          (p_X x).toReal * (Qstar x y).toReal * (s_P * fDivDualTilt f (p_X y).toReal (v y)) := by
      rw [log_rdpfTiltA]; ring
    have hd : ∑ x : X, ∑ y : X, (-(p_X x).toReal * (Qstar x y).toReal * (s_D * d x y)) =
        -(s_D * expectedDistortion p_X Qstar d) := by
      rw [expectedDistortion_def, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
    have hg : ∑ x : X, ∑ y : X, ((p_X x).toReal * (Qstar x y).toReal *
        (s_P * fDivDualTilt f (p_X y).toReal (v y))) =
        s_P * ∑ y : X, (hstar y).toReal * fDivDualTilt f (p_X y).toReal (v y) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      dsimp [hstar]; rw [toReal_channelOutputPMF_apply, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    simp_rw [hpt, Finset.sum_sub_distrib]
    rw [hd, hg]; ring
  have hS3 : ∑ x : X, ∑ y : X, (p_X x).toReal * (Qstar x y).toReal * Real.log (Z x) =
      -oamWFunctional d f p_X s_D s_P h₀ (n + 1) +
        s_P * ∑ y : X, (p_X y).toReal * deriv f ((p_X y).toReal / v y) := by
    have hsumZ : ∑ x : X, ∑ y : X, (p_X x).toReal * (Qstar x y).toReal * Real.log (Z x) =
        ∑ x : X, (p_X x).toReal * Real.log (Z x) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have heq : ∑ y : X, (p_X x).toReal * (Qstar x y).toReal * Real.log (Z x) =
          (p_X x).toReal * (∑ y : X, (Qstar x y).toReal) * Real.log (Z x) := by
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [heq, (Qstar x).sum_toReal_eq_one, mul_one]
    rw [hsumZ, oamWFunctional_apply, rdpfDualObjReal_def]
    change _ = -(-s_D * 0 - s_P * 0 + s_P * (∑ y : X, (p_X y).toReal *
        deriv f ((p_X y).toReal / (hn2 y).toReal)) -
      ∑ x : X, (p_X x).toReal * Real.log (∑ y : X, (hn1 y).toReal *
        rdpfTiltA d f p_X s_D s_P (fun i ↦ (hn2 i).toReal) x y)) + _
    dsimp [v, Z]; ring
  have hobj_star : rdpfDoubleObjReal d f p_X 0 0 s_D s_P Qstar hstar =
      channelMutualInfoNat p_X Qstar + s_D * expectedDistortion p_X Qstar d +
        s_P * pmfFDivReal f p_X hstar := by
    rw [rdpfDoubleObjReal_def, ← channelMutualInfoENN_eq_channelKL_outputPMF,
      toReal_channelMutualInfoENN]; ring
  have hbreg_eq : (∑ y : X, (hstar y).toReal * fDivDualTilt f (p_X y).toReal (v y)) +
      (∑ y : X, (p_X y).toReal * deriv f ((p_X y).toReal / v y)) =
      pmfFDivReal f p_X hstar - pmfFDivBregman f p_X hstar v := by
    rw [pmfFDivBregman_def, fDivCoordSum_def, ← Finset.sum_add_distrib]
    have hsum : (∑ y : X, ((hstar y).toReal * fDivDualTilt f (p_X y).toReal (v y) +
        (p_X y).toReal * deriv f ((p_X y).toReal / v y))) =
        (∑ y : X, v y * f ((p_X y).toReal / v y)) +
          ∑ y : X, ((hstar y).toReal - v y) * fDivDualTilt f (p_X y).toReal (v y) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [fDivDualTilt_def]; field_simp [(hv_pos y).ne']; ring
    rw [hsum]; ring
  have hsb : s_P * (∑ y : X, (hstar y).toReal * fDivDualTilt f (p_X y).toReal (v y)) +
      s_P * (∑ y : X, (p_X y).toReal * deriv f ((p_X y).toReal / v y)) =
      s_P * pmfFDivReal f p_X hstar - s_P * pmfFDivBregman f p_X hstar v := by
    rw [← mul_add, hbreg_eq, mul_sub]
  dsimp [Qn, Qn1, hn1, hn2, v] at *
  linarith

/-- **One-step Fejér KL descent** when `ENNReal.ofReal s_P * pmfFDiv f p_X hstar ≠ ⊤`. -/
theorem oam_fejer_kl_le {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hdiff : DifferentiableOn ℝ f (Set.Ioi 0)) (d : X → X → ℝ) (s_D : ℝ) {s_P : ℝ}
    (hsP : 0 ≤ s_P) {p_X h₀ : PMF X} (hp : ∀ x, p_X x ≠ 0) (hh₀ : ∀ y, h₀ y ≠ 0)
    {Qstar : DiscreteChannel X X}
    (hfin : ENNReal.ofReal s_P * pmfFDiv f p_X (channelOutputPMF p_X Qstar) ≠ ⊤) (n : ℕ) :
    let hstar := channelOutputPMF p_X Qstar
    oamWFunctional d f p_X s_D s_P h₀ (n + 1) -
        rdpfDoubleObjReal d f p_X 0 0 s_D s_P Qstar hstar ≤
      channelJointKL p_X Qstar (oamChannelSeq d f p_X s_D s_P h₀ n) -
        channelJointKL p_X Qstar (oamChannelSeq d f p_X s_D s_P h₀ (n + 1)) := by
  intro hstar
  have hstep := oam_fejer_bregman_step hf hf1 hdiff d s_D hsP hp hh₀ Qstar n
  have hbreg_nn : 0 ≤ s_P * pmfFDivBregman f p_X hstar
      (fun y ↦ (oamMarginalSeq d f p_X s_D s_P h₀ (n + 2) y).toReal) := by
    rcases hsP.eq_or_lt with rfl | hsP_pos
    · simp
    · have hdiv_ne : pmfFDiv f p_X hstar ≠ ⊤ := fun htop ↦
        hfin (by rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hsP_pos).ne'])
      have hv_pos : ∀ y, 0 < (oamMarginalSeq d f p_X s_D s_P h₀ (n + 2) y).toReal := fun y ↦
        ENNReal.toReal_pos (oamMarginalSeq_pos hf hf1 hdiff d s_D hsP hp hh₀ (n + 2) y)
          ((oamMarginalSeq d f p_X s_D s_P h₀ (n + 2)).apply_ne_top y)
      exact mul_nonneg hsP_pos.le (pmfFDivBregman_nonneg hf hf1 hdiff hp hdiv_ne hv_pos)
  linarith

private lemma rdpfDoubleObjReal_minimizer_le_oamW {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hdiff : DifferentiableOn ℝ f (Set.Ioi 0)) (d : X → X → ℝ) (s_D : ℝ)
    {s_P : ℝ} (hsP : 0 ≤ s_P) {p_X h₀ : PMF X} (hp : ∀ x, p_X x ≠ 0) (hh₀ : ∀ y, h₀ y ≠ 0)
    {Qstar : DiscreteChannel X X}
    (hfin : ENNReal.ofReal s_P * pmfFDiv f p_X (channelOutputPMF p_X Qstar) ≠ ⊤)
    (hmin : ∀ (Q : DiscreteChannel X X) (h : PMF X),
      rdpfDoubleObj d f p_X 0 0 s_D s_P Qstar (channelOutputPMF p_X Qstar) ≤
        rdpfDoubleObj d f p_X 0 0 s_D s_P Q h) (n : ℕ) :
    rdpfDoubleObjReal d f p_X 0 0 s_D s_P Qstar (channelOutputPMF p_X Qstar) ≤
      oamWFunctional d f p_X s_D s_P h₀ n := by
  set hstar := channelOutputPMF p_X Qstar
  set Qn := oamChannelSeq d f p_X s_D s_P h₀ n
  set hn := oamMarginalSeq d f p_X s_D s_P h₀ n
  have hKL_star : channelKL p_X Qstar hstar ≠ ⊤ := by
    rw [← channelMutualInfoENN_eq_channelKL_outputPMF]
    exact channelMutualInfoENN_ne_top p_X Qstar
  have hKL_n : channelKL p_X Qn hn ≠ ⊤ :=
    channelKL_ne_top fun _ _ _ _ ↦ oamMarginalSeq_pos hf hf1 hdiff d s_D hsP hp hh₀ n _
  have hdiv_n : ENNReal.ofReal s_P * pmfFDiv f p_X (channelOutputPMF p_X Qn) ≠ ⊤ := by
    rw [channelOutputPMF_oamChannelSeq hf hf1 hdiff d s_D hsP hp hh₀ n]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (pmfFDivReal_eq_sum_of_forall_ne_zero hf hf1 hp
        (oamMarginalSeq_pos hf hf1 hdiff d s_D hsP hp hh₀ (n + 1))).1
  have hE := hmin Qn hn
  rw [rdpfDoubleObj_eq_coe d f p_X 0 0 hsP hKL_star hfin,
    rdpfDoubleObj_eq_coe d f p_X 0 0 hsP hKL_n hdiv_n, EReal.coe_le_coe_iff] at hE
  dsimp [Qn, hn] at hE
  rw [← oamVFunctional_apply,
    oamVFunctional_eq_oamWFunctional hf hf1 hdiff d s_D hsP hp hh₀ n] at hE
  exact hE

/-- **Fejér KL antitonicity**: for any global minimizer `(Qstar, channelOutputPMF p_X Qstar)`
with `ENNReal.ofReal s_P * pmfFDiv f p_X hstar ≠ ⊤`, `n ↦ KL(p_X Q* || p_X Q^{(n+1)})` is
antitone. -/
theorem oamJointKL_antitone_of_minimizer {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hdiff : DifferentiableOn ℝ f (Set.Ioi 0)) (d : X → X → ℝ) (s_D : ℝ)
    {s_P : ℝ} (hsP : 0 ≤ s_P) {p_X h₀ : PMF X} (hp : ∀ x, p_X x ≠ 0) (hh₀ : ∀ y, h₀ y ≠ 0)
    {Qstar : DiscreteChannel X X}
    (hfin : ENNReal.ofReal s_P * pmfFDiv f p_X (channelOutputPMF p_X Qstar) ≠ ⊤)
    (hmin : ∀ (Q : DiscreteChannel X X) (h : PMF X),
      rdpfDoubleObj d f p_X 0 0 s_D s_P Qstar (channelOutputPMF p_X Qstar) ≤
        rdpfDoubleObj d f p_X 0 0 s_D s_P Q h) :
    Antitone (fun n ↦ channelJointKL p_X Qstar (oamChannelSeq d f p_X s_D s_P h₀ n)) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have hkl := oam_fejer_kl_le hf hf1 hdiff d s_D hsP hp hh₀ hfin n
  have hopt := rdpfDoubleObjReal_minimizer_le_oamW hf hf1 hdiff d s_D hsP hp hh₀ hfin hmin (n + 1)
  linarith

/-- **Fejér telescoping sum bound** (`main.tex` lines 1012–1018):
$\sum_{k=0}^{N-1} (W[h^{(k+1)}] - V^*) \le \mathrm{KL}(p_X Q^* \Vert p_X Q^{(1)}) -
\mathrm{KL}(p_X Q^* \Vert p_X Q^{(N+1)}) \le \mathrm{KL}(p_X Q^* \Vert p_X Q^{(1)})$. -/
theorem sum_oamWFunctional_sub_le {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hdiff : DifferentiableOn ℝ f (Set.Ioi 0)) (d : X → X → ℝ) (s_D : ℝ)
    {s_P : ℝ} (hsP : 0 ≤ s_P) {p_X h₀ : PMF X} (hp : ∀ x, p_X x ≠ 0) (hh₀ : ∀ y, h₀ y ≠ 0)
    {Qstar : DiscreteChannel X X}
    (hfin : ENNReal.ofReal s_P * pmfFDiv f p_X (channelOutputPMF p_X Qstar) ≠ ⊤) (N : ℕ) :
    let Vstar := rdpfDoubleObjReal d f p_X 0 0 s_D s_P Qstar (channelOutputPMF p_X Qstar)
    ∑ k ∈ Finset.range N, (oamWFunctional d f p_X s_D s_P h₀ (k + 1) - Vstar) ≤
      channelJointKL p_X Qstar (oamChannelSeq d f p_X s_D s_P h₀ 0) -
        channelJointKL p_X Qstar (oamChannelSeq d f p_X s_D s_P h₀ N) ∧
      ∑ k ∈ Finset.range N, (oamWFunctional d f p_X s_D s_P h₀ (k + 1) - Vstar) ≤
        channelJointKL p_X Qstar (oamChannelSeq d f p_X s_D s_P h₀ 0) := by
  intro Vstar
  have hsum : ∑ k ∈ Finset.range N, (oamWFunctional d f p_X s_D s_P h₀ (k + 1) - Vstar) ≤
      ∑ k ∈ Finset.range N,
        (channelJointKL p_X Qstar (oamChannelSeq d f p_X s_D s_P h₀ k) -
          channelJointKL p_X Qstar (oamChannelSeq d f p_X s_D s_P h₀ (k + 1))) :=
    Finset.sum_le_sum fun k _ ↦ oam_fejer_kl_le hf hf1 hdiff d s_D hsP hp hh₀ hfin k
  have htel : ∑ k ∈ Finset.range N,
      (channelJointKL p_X Qstar (oamChannelSeq d f p_X s_D s_P h₀ k) -
        channelJointKL p_X Qstar (oamChannelSeq d f p_X s_D s_P h₀ (k + 1))) =
      channelJointKL p_X Qstar (oamChannelSeq d f p_X s_D s_P h₀ 0) -
        channelJointKL p_X Qstar (oamChannelSeq d f p_X s_D s_P h₀ N) :=
    Finset.sum_range_sub'
      (fun k ↦ channelJointKL p_X Qstar (oamChannelSeq d f p_X s_D s_P h₀ k)) N
  have h1 := hsum.trans_eq htel
  exact ⟨h1, h1.trans (sub_le_self _ (channelJointKL_nonneg ..))⟩

/-- **Convergence of `oamWFunctional` to the global double-minimization optimum $V^*$**
(`main.tex` line 1020). -/
theorem tendsto_oamWFunctional {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hdiff : DifferentiableOn ℝ f (Set.Ioi 0)) (d : X → X → ℝ) (s_D : ℝ) {s_P : ℝ}
    (hsP : 0 ≤ s_P) {p_X h₀ : PMF X} (hp : ∀ x, p_X x ≠ 0) (hh₀ : ∀ y, h₀ y ≠ 0)
    {Qstar : DiscreteChannel X X}
    (hfin : ENNReal.ofReal s_P * pmfFDiv f p_X (channelOutputPMF p_X Qstar) ≠ ⊤)
    (hmin : ∀ (Q : DiscreteChannel X X) (h : PMF X),
      rdpfDoubleObj d f p_X 0 0 s_D s_P Qstar (channelOutputPMF p_X Qstar) ≤
        rdpfDoubleObj d f p_X 0 0 s_D s_P Q h) :
    Tendsto (oamWFunctional d f p_X s_D s_P h₀) atTop
      (𝓝 (rdpfDoubleObjReal d f p_X 0 0 s_D s_P Qstar (channelOutputPMF p_X Qstar))) := by
  set Vstar := rdpfDoubleObjReal d f p_X 0 0 s_D s_P Qstar (channelOutputPMF p_X Qstar)
  set C := channelJointKL p_X Qstar (oamChannelSeq d f p_X s_D s_P h₀ 0)
  have hantiW := (oam_monotone_descent hf hf1 hdiff d s_D hsP hp hh₀).2.2.2.2
  have hlow (n : ℕ) : Vstar ≤ oamWFunctional d f p_X s_D s_P h₀ n :=
    rdpfDoubleObjReal_minimizer_le_oamW hf hf1 hdiff d s_D hsP hp hh₀ hfin hmin n
  have hbound (N : ℕ) : (N : ℝ) * (oamWFunctional d f p_X s_D s_P h₀ N - Vstar) ≤ C := by
    have hmul : (N : ℝ) * (oamWFunctional d f p_X s_D s_P h₀ N - Vstar) =
        ∑ _k ∈ Finset.range N, (oamWFunctional d f p_X s_D s_P h₀ N - Vstar) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hsum_le : ∑ _k ∈ Finset.range N, (oamWFunctional d f p_X s_D s_P h₀ N - Vstar) ≤
        ∑ k ∈ Finset.range N, (oamWFunctional d f p_X s_D s_P h₀ (k + 1) - Vstar) := by
      refine Finset.sum_le_sum fun k hk ↦ sub_le_sub_right (hantiW ?_) Vstar
      exact Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    exact hmul.le.trans (hsum_le.trans (sum_oamWFunctional_sub_le hf hf1 hdiff d s_D hsP hp hh₀
      hfin N).2)
  have hup_lim : Tendsto (fun N : ℕ ↦ Vstar + C / (N : ℝ)) atTop (𝓝 (Vstar + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at hup_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_lim
    (Eventually.of_forall hlow) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdiv : oamWFunctional d f p_X s_D s_P h₀ N - Vstar ≤ C / (N : ℝ) :=
    (le_div_iff₀' hN_pos).mpr (hbound N)
  linarith

/-- **Convergence of `oamVFunctional` to the global double-minimization optimum $V^*$**. -/
theorem tendsto_oamVFunctional {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hdiff : DifferentiableOn ℝ f (Set.Ioi 0)) (d : X → X → ℝ) (s_D : ℝ) {s_P : ℝ}
    (hsP : 0 ≤ s_P) {p_X h₀ : PMF X} (hp : ∀ x, p_X x ≠ 0) (hh₀ : ∀ y, h₀ y ≠ 0)
    {Qstar : DiscreteChannel X X}
    (hfin : ENNReal.ofReal s_P * pmfFDiv f p_X (channelOutputPMF p_X Qstar) ≠ ⊤)
    (hmin : ∀ (Q : DiscreteChannel X X) (h : PMF X),
      rdpfDoubleObj d f p_X 0 0 s_D s_P Qstar (channelOutputPMF p_X Qstar) ≤
        rdpfDoubleObj d f p_X 0 0 s_D s_P Q h) :
    Tendsto (oamVFunctional d f p_X s_D s_P h₀) atTop
      (𝓝 (rdpfDoubleObjReal d f p_X 0 0 s_D s_P Qstar (channelOutputPMF p_X Qstar))) := by
  refine (tendsto_oamWFunctional hf hf1 hdiff d s_D hsP hp hh₀ hfin hmin).congr fun n ↦ ?_
  exact (oamVFunctional_eq_oamWFunctional hf hf1 hdiff d s_D hsP hp hh₀ n).symm

end FejerKL

/-! ### 3. Finite-Alphabet Pinsker Inequality and Continuity of `pmfFDiv` -/

section PinskerAndFDivContinuity

/-- **Finite-alphabet Pinsker inequality (`ℝ≥0∞`)**:
$\left(\sum_{z \in \alpha} |p(z) - q(z)|\right)^2 \le 2\, D_{\mathrm{KL}}(p \Vert q)$
unconditionally for all `p, q : PMF α`. -/
theorem pmf_sum_abs_sq_le_two_mul_klDiv {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p q : PMF α) :
    ENNReal.ofReal ((∑ z : α, |(p z).toReal - (q z).toReal|) ^ 2) ≤
      2 * klDiv p.toMeasure q.toMeasure := by
  classical
  let A : Finset α := Finset.univ.filter (fun z ↦ (q z).toReal ≤ (p z).toReal)
  let s : Set α := {z | (q z).toReal ≤ (p z).toReal}
  have hs_meas : MeasurableSet s := (Set.toFinite s).measurableSet
  have hA_eq : (A : Set α) = s := by ext z; simp [A, s]
  have hp_meas : p.toMeasure.real s = ∑ z ∈ A, (p z).toReal := by
    rw [← hA_eq, Measure.real, PMF.toMeasure_apply_finset p A]
    rw [ENNReal.toReal_sum fun z _ ↦ p.apply_ne_top z]
  have hq_meas : q.toMeasure.real s = ∑ z ∈ A, (q z).toReal := by
    rw [← hA_eq, Measure.real, PMF.toMeasure_apply_finset q A]
    rw [ENNReal.toReal_sum fun z _ ↦ q.apply_ne_top z]
  have hsum_abs : ∑ z : α, |(p z).toReal - (q z).toReal| =
      2 * (p.toMeasure.real s - q.toMeasure.real s) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun z ↦ (q z).toReal ≤ (p z).toReal)]
    have h1 : ∑ z ∈ A, |(p z).toReal - (q z).toReal| =
        ∑ z ∈ A, ((p z).toReal - (q z).toReal) :=
      Finset.sum_congr rfl fun z hz ↦ abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hz).2)
    have h2 : ∑ z ∈ Finset.univ.filter (fun z ↦ ¬ (q z).toReal ≤ (p z).toReal),
        |(p z).toReal - (q z).toReal| =
        ∑ z ∈ Finset.univ.filter (fun z ↦ ¬ (q z).toReal ≤ (p z).toReal),
          ((q z).toReal - (p z).toReal) :=
      Finset.sum_congr rfl fun z hz ↦ by
        rw [abs_sub_comm]; exact abs_of_nonneg (sub_nonneg.mpr (not_le.mp
          (Finset.mem_filter.mp hz).2).le)
    have hAc_p : ∑ z ∈ Finset.univ.filter (fun z ↦ ¬ (q z).toReal ≤ (p z).toReal), (p z).toReal =
        1 - p.toMeasure.real s := by
      have hpart := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun z ↦ (q z).toReal ≤ (p z).toReal) (f := fun z ↦ (p z).toReal)
      rw [p.sum_toReal_eq_one] at hpart
      change ∑ z ∈ A, (p z).toReal + _ = 1 at hpart; linarith [hp_meas]
    have hAc_q : ∑ z ∈ Finset.univ.filter (fun z ↦ ¬ (q z).toReal ≤ (p z).toReal), (q z).toReal =
        1 - q.toMeasure.real s := by
      have hpart := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun z ↦ (q z).toReal ≤ (p z).toReal) (f := fun z ↦ (q z).toReal)
      rw [q.sum_toReal_eq_one] at hpart
      change ∑ z ∈ A, (q z).toReal + _ = 1 at hpart; linarith [hq_meas]
    rw [h1, h2, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hp_meas, hq_meas] at *
    linarith
  have htau := TauCeti.two_mul_sq_measureReal_sub_le_klDiv (μ := p.toMeasure) (ν := q.toMeasure)
    hs_meas
  have hsq : (∑ z : α, |(p z).toReal - (q z).toReal|) ^ 2 =
      2 * (2 * (p.toMeasure.real s - q.toMeasure.real s) ^ 2) := by
    rw [hsum_abs]; ring
  rw [hsq, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  exact mul_le_mul_right htau 2

/-- **Finite-alphabet Pinsker inequality (`ℝ`)** when `klDiv p.toMeasure q.toMeasure ≠ ⊤`. -/
theorem pmf_sum_abs_sq_le_two_mul_klDiv_toReal {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p q : PMF α} (hkl : klDiv p.toMeasure q.toMeasure ≠ ⊤) :
    (∑ z : α, |(p z).toReal - (q z).toReal|) ^ 2 ≤
      2 * (klDiv p.toMeasure q.toMeasure).toReal := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hkl)
    (pmf_sum_abs_sq_le_two_mul_klDiv p q)
  rwa [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h

/-- **Joint-channel Pinsker inequality (`ℝ`)**:
$\left(\sum_{x, y} p_X(x) |Q_1(y \mid x) - Q_2(y \mid x)|\right)^2 \le 2\,
D_{\mathrm{KL}}(p_X Q_1 \Vert p_X Q_2)_{\mathbb{R}}$ whenever `Q₂` dominates `Q₁`. -/
theorem channelJointPMF_sum_abs_sq_le_two_mul_channelJointKL {X : Type*} [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (p_X : PMF X)
    (Q₁ Q₂ : DiscreteChannel X X)
    (hkl : klDiv (channelJointPMF p_X Q₁).toMeasure (channelJointPMF p_X Q₂).toMeasure ≠ ⊤) :
    (∑ x : X, ∑ y : X, (p_X x).toReal * |(Q₁ x y).toReal - (Q₂ x y).toReal|) ^ 2 ≤
      2 * channelJointKL p_X Q₁ Q₂ := by
  have h := pmf_sum_abs_sq_le_two_mul_klDiv_toReal hkl
  rw [Fintype.sum_prod_type, ← channelJointKL_def] at h
  refine le_trans ?_ h
  have heq : ∑ x : X, ∑ y : X, |(channelJointPMF p_X Q₁ (x, y)).toReal -
      (channelJointPMF p_X Q₂ (x, y)).toReal| =
      ∑ x : X, ∑ y : X, (p_X x).toReal * |(Q₁ x y).toReal - (Q₂ x y).toReal| := by
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [channelJointPMF_apply, channelJointPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  rw [heq]

/-- Finiteness of `pmfFDiv f p_X q` for all `q : PMF X` when `p_X` has full support and
`fRecessionSlope f ≠ ⊤`. -/
theorem pmfFDiv_ne_top_of_fRecessionSlope_ne_top {X : Type*} [Fintype X] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) {p_X : PMF X} (hp : ∀ x, p_X x ≠ 0)
    (hrec : fRecessionSlope f ≠ ⊤) (q : PMF X) : pmfFDiv f p_X q ≠ ⊤ := by
  rw [pmfFDiv_def, ← lt_top_iff_ne_top, ENNReal.sum_lt_top]
  intro y _; rw [lt_top_iff_ne_top]
  by_cases hqy : q y = 0
  · rw [ite_eq_left hqy, ite_eq_right (hp y)]
    set L := (fRecessionSlope f).toReal
    have hL : fRecessionSlope f = (L : EReal) :=
      (EReal.coe_toReal hrec (fRecessionSlope_ne_bot hf hf1)).symm
    rw [hL, ← EReal.coe_sub, EReal.real_coe_toENNReal]
    exact ENNReal.mul_ne_top (p_X.apply_ne_top y) ENNReal.ofReal_ne_top
  · rw [ite_eq_right hqy, fDivIntegrand_def, fDivShifted_of_pos f (fDivSubgrad f)
      (div_pos (ENNReal.toReal_pos (hp y) (p_X.apply_ne_top y))
        (ENNReal.toReal_pos hqy (q.apply_ne_top y)))]
    exact ENNReal.mul_ne_top (q.apply_ne_top y) ENNReal.ofReal_ne_top

private lemma tendsto_atTop_of_ereal_tendsto_top {g : ℝ → ℝ}
    (hg : Tendsto (fun t : ℝ ↦ ((g t : ℝ) : EReal)) atTop (𝓝 ⊤)) :
    Tendsto g atTop atTop := by
  rw [tendsto_atTop]; intro B
  have hmem : Set.Ioi ((B : ℝ) : EReal) ∈ 𝓝 (⊤ : EReal) := Ioi_mem_nhds (EReal.coe_lt_top B)
  filter_upwards [hg.eventually hmem] with t ht
  exact (EReal.coe_lt_coe_iff.mp ht).le

private lemma tendsto_ofReal_atTop_iff {g : ℝ → ℝ} (hg : Tendsto g atTop atTop) :
    Tendsto (fun t : ℝ ↦ ENNReal.ofReal (g t)) atTop (𝓝 ⊤) := by
  rw [ENNReal.tendsto_nhds_top_iff_nnreal]; intro C
  filter_upwards [hg.eventually (eventually_gt_atTop (C : ℝ))] with t ht
  exact (ENNReal.ofReal_coe_nnreal ▸ (ENNReal.ofReal_lt_ofReal_iff
    (NNReal.coe_nonneg C |>.trans_lt ht)).mpr ht)

/-- **Continuity of `pmfFDiv f p_X` in `ℝ≥0∞`** up to the simplex boundary whenever
`p_X` has full support and `f` is convex on `(0, ∞)` with `f 1 = 0`. -/
theorem tendsto_pmfFDiv_of_tendsto {X : Type*} [Fintype X] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) {p_X : PMF X} (hp : ∀ y, p_X y ≠ 0)
    {qSeq : ℕ → PMF X} {qLim : PMF X}
    (hq : ∀ y, Tendsto (fun n ↦ (qSeq n y).toReal) atTop (𝓝 (qLim y).toReal)) :
    Tendsto (fun n ↦ pmfFDiv f p_X (qSeq n)) atTop (𝓝 (pmfFDiv f p_X qLim)) := by
  rw [pmfFDiv_def]; simp_rw [pmfFDiv_def]
  set a := fDivSubgrad f
  have hterm (y : X) :
      Tendsto (fun n ↦ @ite ℝ≥0∞ (qSeq n y = 0) (Classical.propDecidable _)
          (@ite ℝ≥0∞ (p_X y = 0) (Classical.propDecidable _) 0
            (p_X y * (fRecessionSlope f - (a : EReal)).toENNReal))
          (qSeq n y * fDivIntegrand f ((p_X y).toReal / (qSeq n y).toReal)))
        atTop
        (𝓝 (@ite ℝ≥0∞ (qLim y = 0) (Classical.propDecidable _)
          (@ite ℝ≥0∞ (p_X y = 0) (Classical.propDecidable _) 0
            (p_X y * (fRecessionSlope f - (a : EReal)).toENNReal))
          (qLim y * fDivIntegrand f ((p_X y).toReal / (qLim y).toReal)))) := by
    have hp_pos := ENNReal.toReal_pos (hp y) (p_X.apply_ne_top y)
    have hrew (q : PMF X) (hqy : q y ≠ 0) :
        q y * fDivIntegrand f ((p_X y).toReal / (q y).toReal) =
          ENNReal.ofReal ((q y).toReal *
            (f ((p_X y).toReal / (q y).toReal) - a * ((p_X y).toReal / (q y).toReal - 1))) := by
      have hq_pos := ENNReal.toReal_pos hqy (q.apply_ne_top y)
      conv_lhs => arg 1; rw [← ENNReal.ofReal_toReal (q.apply_ne_top y)]
      rw [fDivIntegrand_def, fDivShifted_of_pos f a (div_pos hp_pos hq_pos),
        ← ENNReal.ofReal_mul hq_pos.le]
    by_cases hqy0 : qLim y = 0
    · rw [ite_eq_left hqy0, ite_eq_right (hp y)]
      set L := (fRecessionSlope f - (a : EReal)).toENNReal
      let g (t : ℝ) : ℝ := (f t - a * (t - 1)) / t
      have hg_tend : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (g t)) atTop (𝓝 L) := by
        have hg_eq : ∀ t > 0, g t = f t / t - a + a / t := fun t ht ↦ by
          dsimp [g]; field_simp [ht.ne']; ring
        generalize hrec : fRecessionSlope f = R
        have hrec_tend := hrec ▸ tendsto_fRecessionSlope hf hf1
        induction R using EReal.rec with
        | bot => exact absurd hrec (fRecessionSlope_ne_bot hf hf1)
        | coe r =>
          have hreal := EReal.tendsto_coe.mp hrec_tend
          have hgt : Tendsto g atTop (𝓝 (r - a)) := by
            have h1 : Tendsto (fun t : ℝ ↦ f t / t - a + a / t) atTop (𝓝 (r - a + 0)) :=
              (hreal.sub tendsto_const_nhds).add (tendsto_const_nhds.div_atTop tendsto_id)
            rw [add_zero] at h1
            exact h1.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ (hg_eq t ht).symm)
          have hL_eq : L = ENNReal.ofReal (r - a) := by
            dsimp [L]; rw [hrec, ← EReal.coe_sub, EReal.real_coe_toENNReal]
          rw [hL_eq]; exact (ENNReal.continuous_ofReal.tendsto _).comp hgt
        | top =>
          have htop : Tendsto (fun t : ℝ ↦ f t / t) atTop atTop :=
            tendsto_atTop_of_ereal_tendsto_top hrec_tend
          have hgt : Tendsto g atTop atTop := by
            have h1 : Tendsto (fun t : ℝ ↦ f t / t - a + a / t) atTop atTop :=
              ((htop.atTop_add tendsto_const_nhds).congr fun t ↦ rfl).atTop_add
                (tendsto_const_nhds.div_atTop tendsto_id)
            exact h1.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ (hg_eq t ht).symm)
          have hL_eq : L = ⊤ := by
            dsimp [L]; rw [hrec, sub_eq_add_neg, ← EReal.coe_neg, EReal.top_add_coe,
              EReal.toENNReal_top]
          rw [hL_eq]; exact tendsto_ofReal_atTop_iff hgt
      let fac (n : ℕ) : ℝ≥0∞ :=
        if qSeq n y = 0 then L else ENNReal.ofReal (g ((p_X y).toReal / (qSeq n y).toReal))
      have hfac_tend : Tendsto fac atTop (𝓝 L) := by
        rw [tendsto_nhds]; intro U hU hLU
        obtain ⟨M, hM⟩ := eventually_atTop.mp (hg_tend.eventually (hU.mem_nhds hLU))
        let δ : ℝ := (p_X y).toReal / max 1 M
        have hδ : 0 < δ := div_pos hp_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 M))
        have hq0 : Tendsto (fun n ↦ (qSeq n y).toReal) atTop (𝓝 0) := by
          simpa [hqy0] using hq y
        filter_upwards [hq0.eventually (Iio_mem_nhds hδ)] with n hn
        change fac n ∈ U; dsimp [fac]; split_ifs with hqn0
        · exact hLU
        · have hqn_pos := ENNReal.toReal_pos hqn0 ((qSeq n).apply_ne_top y)
          have ht_ge : M ≤ (p_X y).toReal / (qSeq n y).toReal := by
            refine (le_max_right 1 M).trans ?_
            rw [le_div_iff₀ hqn_pos]
            have hle : max 1 M * (qSeq n y).toReal ≤ max 1 M * δ :=
              mul_le_mul_of_nonneg_left (le_of_lt hn) (le_trans zero_le_one (le_max_left 1 M))
            rwa [show max 1 M * δ = (p_X y).toReal from
              mul_div_cancel₀ _ (lt_of_lt_of_le zero_lt_one (le_max_left 1 M)).ne'] at hle
          exact hM _ ht_ge
      have hmul_tend :=
        ((ENNReal.continuous_const_mul (p_X.apply_ne_top y)).tendsto L).comp hfac_tend
      refine hmul_tend.congr fun n ↦ ?_
      dsimp [Function.comp_def, fac]; split_ifs with hqn0
      · rfl
      · rw [hrew (qSeq n) hqn0]
        have hq_pos := ENNReal.toReal_pos hqn0 ((qSeq n).apply_ne_top y)
        conv_lhs => arg 1; rw [← ENNReal.ofReal_toReal (p_X.apply_ne_top y)]
        rw [← ENNReal.ofReal_mul hp_pos.le]
        congr 1; dsimp [g]; field_simp [hq_pos.ne', hp_pos.ne']
    · rw [ite_eq_right hqy0, hrew qLim hqy0]
      have hq_pos := ENNReal.toReal_pos hqy0 (qLim.apply_ne_top y)
      have hev_pos : ∀ᶠ n in atTop, qSeq n y ≠ 0 := by
        filter_upwards [(hq y).eventually (Ioi_mem_nhds hq_pos)] with n hn h0
        simp [h0] at hn
      have hcont_at : ContinuousAt
          (fun v : ℝ ↦ v * (f ((p_X y).toReal / v) - a * ((p_X y).toReal / v - 1)))
          (qLim y).toReal := by
        have hfc : ContinuousAt f ((p_X y).toReal / (qLim y).toReal) :=
          hf.continuousOn_interior.continuousAt
            (by rw [interior_Ioi]; exact Ioi_mem_nhds (div_pos hp_pos hq_pos))
        have hdivc : ContinuousAt (fun v : ℝ ↦ (p_X y).toReal / v) (qLim y).toReal :=
          continuousAt_const.div continuousAt_id hq_pos.ne'
        exact continuousAt_id.mul ((hfc.comp hdivc).sub
          (continuousAt_const.mul (hdivc.sub continuousAt_const)))
      have hreal_tend := (hcont_at.tendsto).comp (hq y)
      have henn_tend := (ENNReal.continuous_ofReal.tendsto _).comp hreal_tend
      refine henn_tend.congr' (hev_pos.mono fun n hn ↦ ?_)
      dsimp [Function.comp_def]; rw [ite_eq_right hn, hrew (qSeq n) hn]
  classical
  have hsum_tend : ∀ s : Finset X,
      Tendsto (fun n ↦ ∑ y ∈ s, @ite ℝ≥0∞ (qSeq n y = 0) (Classical.propDecidable _)
          (@ite ℝ≥0∞ (p_X y = 0) (Classical.propDecidable _) 0
            (p_X y * (fRecessionSlope f - (a : EReal)).toENNReal))
          (qSeq n y * fDivIntegrand f ((p_X y).toReal / (qSeq n y).toReal)))
        atTop
        (𝓝 (∑ y ∈ s, @ite ℝ≥0∞ (qLim y = 0) (Classical.propDecidable _)
          (@ite ℝ≥0∞ (p_X y = 0) (Classical.propDecidable _) 0
            (p_X y * (fRecessionSlope f - (a : EReal)).toENNReal))
          (qLim y * fDivIntegrand f ((p_X y).toReal / (qLim y).toReal)))) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert y₀ J hy₀ ih =>
      simp_rw [Finset.sum_insert hy₀]; exact (hterm y₀).add ih
  exact hsum_tend Finset.univ

end PinskerAndFDivContinuity

/-! ### 4. Full-Sequence Convergence (`\label{th:OAM}`, `main.tex` lines 358–364) -/

section OAMConvergenceMain
variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

private lemma tendsto_atTop_of_antitone_of_subseq {a : ℕ → ℝ} {φ : ℕ → ℕ} {L : ℝ}
    (ha : Antitone a) (hφ : StrictMono φ) (hsub : Tendsto (a ∘ φ) atTop (𝓝 L)) :
    Tendsto a atTop (𝓝 L) := by
  rw [tendsto_order]; refine ⟨fun b hb ↦ Eventually.of_forall fun n ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hsub.eventually (Ioi_mem_nhds hb))
    exact (hk₀ (max k₀ n) (le_max_left k₀ n)).trans_le
      (ha ((le_max_right k₀ n).trans (hφ.id_le (max k₀ n))))
  · obtain ⟨k, hk⟩ := (hsub.eventually (Iio_mem_nhds hb)).exists
    exact (eventually_ge_atTop (φ k)).mono fun n hn ↦ (ha hn).trans_lt hk

private lemma continuous_sum_univ_real {ι : Type*} [Fintype ι] {α : Type*} [TopologicalSpace α]
    {g : ι → α → ℝ} (hg : ∀ i, Continuous (g i)) : Continuous (fun a : α ↦ ∑ i : ι, g i a) := by
  classical
  have hind : ∀ s : Finset ι, Continuous (fun a : α ↦ ∑ i ∈ s, g i a) := by
    intro s; induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert i₀ J hy₀ ih => simp_rw [Finset.sum_insert hy₀]; exact (hg i₀).add ih
  exact hind Finset.univ

private lemma tendsto_sum_univ_real {ι : Type*} [Fintype ι] {g : ι → ℕ → ℝ} {L : ι → ℝ}
    (hg : ∀ i, Tendsto (g i) atTop (𝓝 (L i))) :
    Tendsto (fun n ↦ ∑ i : ι, g i n) atTop (𝓝 (∑ i : ι, L i)) := by
  classical
  have hind : ∀ s : Finset ι,
      Tendsto (fun n ↦ ∑ i ∈ s, g i n) atTop (𝓝 (∑ i ∈ s, L i)) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert i₀ J hy₀ ih => simp_rw [Finset.sum_insert hy₀]; exact (hg i₀).add ih
  exact hind Finset.univ

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
private lemma channelMutualInfoNat_eq_negMulLog' (p_X : PMF X) (Q : DiscreteChannel X X) :
    channelMutualInfoNat p_X Q =
      (∑ y : X, Real.negMulLog (∑ x : X, (p_X x).toReal * (Q x y).toReal)) -
        ∑ x : X, ∑ y : X, (p_X x).toReal * Real.negMulLog (Q x y).toReal := by
  rw [channelMutualInfoNat_def, Finset.sum_comm,
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun x y ↦ (p_X x).toReal * Real.negMulLog (Q x y).toReal),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_; set qy := (channelOutputPMF p_X Q y).toReal
  have hqy_sum : qy = ∑ x : X, (p_X x).toReal * (Q x y).toReal :=
    toReal_channelOutputPMF_apply p_X Q y
  rw [← hqy_sum]; by_cases hqy0 : qy = 0
  · have hterm0 : ∀ x : X, (p_X x).toReal * (Q x y).toReal = 0 := fun x ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mp (hqy_sum.symm.trans hqy0) x
        (Finset.mem_univ x)
    rw [Finset.sum_eq_zero fun x _ ↦ by rw [hterm0 x, zero_mul], Finset.sum_eq_zero fun x _ ↦ by
      rcases mul_eq_zero.mp (hterm0 x) with hp0 | hQ0 <;> [simp [hp0]; simp [hQ0]]]
    simp [hqy0]
  · have hsplit (x : X) : (p_X x).toReal * (Q x y).toReal * Real.log ((Q x y).toReal / qy) =
        -(p_X x).toReal * Real.negMulLog (Q x y).toReal -
          (p_X x).toReal * (Q x y).toReal * Real.log qy := by
      by_cases hQ0 : (Q x y).toReal = 0; · simp [hQ0]
      rw [Real.log_div hQ0 hqy0, Real.negMulLog]; ring
    simp_rw [hsplit]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← hqy_sum, Real.negMulLog]
    simp only [neg_mul, Finset.sum_neg_distrib]; ring

/-- **Unconditional full-sequence convergence of OAM** (valid for all `s_D : ℝ` and `0 ≤ s_P`,
including `s_P = 0` with infinite recession slope): there exists an optimal channel `Q_inf` with
marginal `h_inf = channelOutputPMF p_X Q_inf` such that `(Q_inf, h_inf)` globally minimizes
`rdpfDoubleObj d f p_X 0 0 s_D s_P`, `oamChannelSeq ... n → Q_inf`,
`oamMarginalSeq ... n → h_inf`, `D(Q^{(n+1)}) → D(Q_inf)`,
`pmfFDiv f p_X (q_Y^{(n+1)}) → pmfFDiv f p_X h_inf` in `ℝ≥0∞`, and
`I(p_X, Q^{(n+1)}) → I(p_X, Q_inf)`. -/
theorem oam_full_convergence {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hdiff : DifferentiableOn ℝ f (Set.Ioi 0)) (d : X → X → ℝ) (s_D : ℝ) {s_P : ℝ}
    (hsP : 0 ≤ s_P) {p_X h₀ : PMF X} (hp : ∀ x, p_X x ≠ 0) (hh₀ : ∀ y, h₀ y ≠ 0) :
    ∃ Q_inf : DiscreteChannel X X,
      let h_inf := channelOutputPMF p_X Q_inf
      let D_s := expectedDistortion p_X Q_inf d
      ENNReal.ofReal s_P * pmfFDiv f p_X h_inf ≠ ⊤ ∧
      (∀ (Q : DiscreteChannel X X) (h : PMF X),
        rdpfDoubleObj d f p_X 0 0 s_D s_P Q_inf h_inf ≤
          rdpfDoubleObj d f p_X 0 0 s_D s_P Q h) ∧
      (∀ x y, Tendsto (fun n ↦ (oamChannelSeq d f p_X s_D s_P h₀ n x y).toReal) atTop
        (𝓝 (Q_inf x y).toReal)) ∧
      (∀ y, Tendsto (fun n ↦ (oamMarginalSeq d f p_X s_D s_P h₀ n y).toReal) atTop
        (𝓝 (h_inf y).toReal)) ∧
      Tendsto (fun n ↦ expectedDistortion p_X (oamChannelSeq d f p_X s_D s_P h₀ n) d) atTop
        (𝓝 D_s) ∧
      Tendsto (fun n ↦ pmfFDiv f p_X (channelOutputPMF p_X
          (oamChannelSeq d f p_X s_D s_P h₀ n))) atTop (𝓝 (pmfFDiv f p_X h_inf)) ∧
      Tendsto (fun n ↦ channelMutualInfoNat p_X (oamChannelSeq d f p_X s_D s_P h₀ n)) atTop
        (𝓝 (channelMutualInfoNat p_X Q_inf)) := by
  let _ : Nonempty X := ⟨p_X.support_nonempty.some⟩
  let S : Set (X → X → ℝ) := {W | (∀ x y, 0 ≤ W x y) ∧ ∀ x, ∑ y : X, W x y = 1}
  have hcoord : ∀ x y : X, Continuous (fun W : X → X → ℝ ↦ W x y) := fun x y ↦
    (continuous_apply y).comp (continuous_apply (i := x))
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {W : X → X → ℝ | ∀ x y, 0 ≤ W x y} := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
        isClosed_le continuous_const (hcoord x y)
    have h2 : IsClosed {W : X → X → ℝ | ∀ x, ∑ y : X, W x y = 1} := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun x ↦ isClosed_eq (continuous_sum_univ_real fun y ↦ hcoord x y)
        continuous_const
    exact h1.inter h2
  have hS_compact : IsCompact S :=
    (isCompact_univ_pi fun _ : X ↦ isCompact_univ_pi fun _ : X ↦ isCompact_Icc).of_isClosed_subset
      hS_closed fun W hW x _ y _ ↦ ⟨hW.1 x y,
        (Finset.single_le_sum (fun y' _ ↦ hW.1 x y') (Finset.mem_univ y)).trans_eq (hW.2 x)⟩
  let WSeq (n : ℕ) (x y : X) : ℝ := (oamChannelSeq d f p_X s_D s_P h₀ n x y).toReal
  have hW_mem (n : ℕ) : WSeq n ∈ S :=
    ⟨fun _ _ ↦ ENNReal.toReal_nonneg,
      fun x ↦ (oamChannelSeq d f p_X s_D s_P h₀ n x).sum_toReal_eq_one⟩
  obtain ⟨W_inf, hW_inf, φ, hφ_mono, hφ_tend⟩ := hS_compact.tendsto_subseq hW_mem
  let Q_inf : DiscreteChannel X X :=
    fun x ↦ PMF.ofFintype (fun y ↦ ENNReal.ofReal (W_inf x y)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hW_inf.1 x y, hW_inf.2 x, ENNReal.ofReal_one])
  have hQ_inf_toReal (x y : X) : (Q_inf x y).toReal = W_inf x y :=
    ENNReal.toReal_ofReal (hW_inf.1 x y)
  have hφ_coord (x y : X) :
      Tendsto (fun k ↦ (oamChannelSeq d f p_X s_D s_P h₀ (φ k) x y).toReal) atTop
        (𝓝 (Q_inf x y).toReal) := by
    rw [hQ_inf_toReal]; exact ((hcoord x y).tendsto W_inf).comp hφ_tend
  set h_inf := channelOutputPMF p_X Q_inf
  obtain ⟨Q₀, h₀_opt, h₀_marg, h₀_fin, h₀_min⟩ :=
    exists_minimizer_rdpfDoubleObj hf hf1 d 0 0 s_D hsP p_X
  have h₀_fin' : ENNReal.ofReal s_P * pmfFDiv f p_X (channelOutputPMF p_X Q₀) ≠ ⊤ :=
    h₀_marg ▸ h₀_fin
  have h₀_min' : ∀ Q h, rdpfDoubleObj d f p_X 0 0 s_D s_P Q₀ (channelOutputPMF p_X Q₀) ≤
      rdpfDoubleObj d f p_X 0 0 s_D s_P Q h := h₀_marg ▸ h₀_min
  set Vstar := rdpfDoubleObjReal d f p_X 0 0 s_D s_P Q₀ (channelOutputPMF p_X Q₀)
  have hV_tend := tendsto_oamVFunctional hf hf1 hdiff d s_D hsP hp hh₀ h₀_fin' h₀_min'
  let MSeq (n : ℕ) : ℝ := rdpfDoubleObjReal d f p_X 0 0 s_D s_P
    (oamChannelSeq d f p_X s_D s_P h₀ n) (oamMarginalSeq d f p_X s_D s_P h₀ (n + 1))
  have hM_tend : Tendsto MSeq atTop (𝓝 Vstar) := by
    have hdesc := oam_monotone_descent hf hf1 hdiff d s_D hsP hp hh₀
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      ((tendsto_add_atTop_iff_nat 1).mpr hV_tend) hV_tend hdesc.1
      (fun n ↦ (hdesc.2.1 n).trans_eq (hdesc.2.2.1 n))
  have hM_sub : Tendsto (MSeq ∘ φ) atTop (𝓝 Vstar) := hM_tend.comp hφ_mono.tendsto_atTop
  let miFn (W : X → X → ℝ) : ℝ :=
    (∑ y : X, Real.negMulLog (∑ x : X, (p_X x).toReal * W x y)) -
      ∑ x : X, ∑ y : X, (p_X x).toReal * Real.negMulLog (W x y)
  have hmi_cont : Continuous miFn :=
    (continuous_sum_univ_real fun y ↦ Real.continuous_negMulLog.comp
      (continuous_sum_univ_real fun x ↦ continuous_const.mul (hcoord x y))).sub
      (continuous_sum_univ_real fun x ↦ continuous_sum_univ_real fun y ↦
        continuous_const.mul (Real.continuous_negMulLog.comp (hcoord x y)))
  have hmi_sub' : Tendsto (fun k ↦ channelMutualInfoNat p_X
      (oamChannelSeq d f p_X s_D s_P h₀ (φ k))) atTop (𝓝 (channelMutualInfoNat p_X Q_inf)) := by
    have ht := (hmi_cont.tendsto W_inf).comp hφ_tend
    rw [show miFn W_inf = channelMutualInfoNat p_X Q_inf by
      dsimp [miFn]; simp_rw [← hQ_inf_toReal]
      exact (channelMutualInfoNat_eq_negMulLog' p_X Q_inf).symm] at ht
    exact ht.congr fun k ↦ by
      dsimp [Function.comp_def, miFn]; exact (channelMutualInfoNat_eq_negMulLog' ..).symm
  let distFn (W : X → X → ℝ) : ℝ := ∑ x : X, ∑ y : X, (p_X x).toReal * W x y * d x y
  have hdist_cont : Continuous distFn := continuous_sum_univ_real fun x ↦
    continuous_sum_univ_real fun y ↦ (continuous_const.mul (hcoord x y)).mul continuous_const
  have hdist_sub : Tendsto (fun k ↦ expectedDistortion p_X
      (oamChannelSeq d f p_X s_D s_P h₀ (φ k)) d) atTop
      (𝓝 (expectedDistortion p_X Q_inf d)) := by
    have ht := (hdist_cont.tendsto W_inf).comp hφ_tend
    rw [show distFn W_inf = expectedDistortion p_X Q_inf d by
      dsimp [distFn]; simp_rw [← hQ_inf_toReal]; exact (expectedDistortion_def ..).symm] at ht
    exact ht.congr fun k ↦ by
      dsimp [Function.comp_def, distFn]; exact (expectedDistortion_def ..).symm
  have hmarg_sub (y : X) :
      Tendsto (fun k ↦ (oamMarginalSeq d f p_X s_D s_P h₀ (φ k + 1) y).toReal)
        atTop (𝓝 (h_inf y).toReal) := by
    have heq (k : ℕ) : (oamMarginalSeq d f p_X s_D s_P h₀ (φ k + 1) y).toReal =
        ∑ x : X, (p_X x).toReal * (oamChannelSeq d f p_X s_D s_P h₀ (φ k) x y).toReal := by
      rw [← channelOutputPMF_oamChannelSeq hf hf1 hdiff d s_D hsP hp hh₀ (φ k),
        toReal_channelOutputPMF_apply]
    simp_rw [heq]; dsimp [h_inf]; rw [toReal_channelOutputPMF_apply]
    exact tendsto_sum_univ_real fun x ↦ tendsto_const_nhds.mul (hφ_coord x y)
  have hfdiv_sub : Tendsto (fun k ↦ pmfFDiv f p_X (oamMarginalSeq d f p_X s_D s_P h₀ (φ k + 1)))
      atTop (𝓝 (pmfFDiv f p_X h_inf)) :=
    tendsto_pmfFDiv_of_tendsto hf hf1 hp hmarg_sub
  have hinf_opt : ENNReal.ofReal s_P * pmfFDiv f p_X h_inf ≠ ⊤ ∧
      rdpfDoubleObjReal d f p_X 0 0 s_D s_P Q_inf h_inf = Vstar := by
    have hMeq (k : ℕ) : MSeq (φ k) =
        channelMutualInfoNat p_X (oamChannelSeq d f p_X s_D s_P h₀ (φ k)) +
          s_D * expectedDistortion p_X (oamChannelSeq d f p_X s_D s_P h₀ (φ k)) d +
          s_P * pmfFDivReal f p_X (oamMarginalSeq d f p_X s_D s_P h₀ (φ k + 1)) := by
      have hkl_eq : (channelKL p_X (oamChannelSeq d f p_X s_D s_P h₀ (φ k))
            (oamMarginalSeq d f p_X s_D s_P h₀ (φ k + 1))).toReal =
          channelMutualInfoNat p_X (oamChannelSeq d f p_X s_D s_P h₀ (φ k)) := by
        rw [← channelOutputPMF_oamChannelSeq hf hf1 hdiff d s_D hsP hp hh₀ (φ k),
          ← channelMutualInfoENN_eq_channelKL_outputPMF, toReal_channelMutualInfoENN]
      dsimp [MSeq]
      rw [rdpfDoubleObjReal_def, hkl_eq,
        channelOutputPMF_oamChannelSeq hf hf1 hdiff d s_D hsP hp hh₀ (φ k)]
      ring
    rcases hsP.eq_or_lt with rfl | hsP_pos
    · refine ⟨by simp, ?_⟩
      have hM_lim := (hmi_sub'.add (hdist_sub.const_mul s_D)).add
        (tendsto_const_nhds (x := (0 : ℝ)))
      have hM_eq' : (fun k ↦ MSeq (φ k)) = fun k ↦
          channelMutualInfoNat p_X (oamChannelSeq d f p_X s_D 0 h₀ (φ k)) +
            s_D * expectedDistortion p_X (oamChannelSeq d f p_X s_D 0 h₀ (φ k)) d + 0 := by
        ext k; rw [hMeq k, zero_mul]
      have hVeq := tendsto_nhds_unique hM_sub (hM_eq' ▸ hM_lim)
      rw [rdpfDoubleObjReal_def, ← channelMutualInfoENN_eq_channelKL_outputPMF,
        toReal_channelMutualInfoENN]
      linarith
    · set R : ℝ := (Vstar - channelMutualInfoNat p_X Q_inf -
          s_D * expectedDistortion p_X Q_inf d) / s_P
      have hdiv_real_sub : Tendsto (fun k ↦ pmfFDivReal f p_X
          (oamMarginalSeq d f p_X s_D s_P h₀ (φ k + 1))) atTop (𝓝 R) := by
        have ht := ((hM_sub.sub hmi_sub').sub (hdist_sub.const_mul s_D)).div_const s_P
        refine ht.congr fun k ↦ ?_
        dsimp [Function.comp_def]; rw [hMeq k]; field_simp [hsP_pos.ne']; ring
      have henn_sub : Tendsto (fun k ↦ pmfFDiv f p_X
          (oamMarginalSeq d f p_X s_D s_P h₀ (φ k + 1))) atTop (𝓝 (ENNReal.ofReal R)) := by
        have ht := (ENNReal.continuous_ofReal.tendsto R).comp hdiv_real_sub
        refine ht.congr fun k ↦ ?_
        have hfin_k := (pmfFDivReal_eq_sum_of_forall_ne_zero hf hf1 hp
          (oamMarginalSeq_pos hf hf1 hdiff d s_D hsP hp hh₀ (φ k + 1))).1
        dsimp [Function.comp_def]; rw [pmfFDivReal_def, ENNReal.ofReal_toReal hfin_k]
      have hdiv_eq : pmfFDiv f p_X h_inf = ENNReal.ofReal R :=
        tendsto_nhds_unique hfdiv_sub henn_sub
      have hR_nn : 0 ≤ R := ge_of_tendsto hdiv_real_sub
        (Eventually.of_forall fun k ↦ pmfFDivReal_nonneg ..)
      have hfin_inf : ENNReal.ofReal s_P * pmfFDiv f p_X h_inf ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hdiv_eq ▸ ENNReal.ofReal_ne_top)
      refine ⟨hfin_inf, ?_⟩
      rw [rdpfDoubleObjReal_def, ← channelMutualInfoENN_eq_channelKL_outputPMF,
        toReal_channelMutualInfoENN, pmfFDivReal_def, hdiv_eq, ENNReal.toReal_ofReal hR_nn]
      dsimp [R]; field_simp [hsP_pos.ne']; ring
  have hmin_inf : ∀ Q h, rdpfDoubleObj d f p_X 0 0 s_D s_P Q_inf h_inf ≤
      rdpfDoubleObj d f p_X 0 0 s_D s_P Q h := by
    intro Q h
    have hKL_inf : channelKL p_X Q_inf h_inf ≠ ⊤ := by
      rw [← channelMutualInfoENN_eq_channelKL_outputPMF]
      exact channelMutualInfoENN_ne_top p_X Q_inf
    have hKL_0 : channelKL p_X Q₀ (channelOutputPMF p_X Q₀) ≠ ⊤ := by
      rw [← channelMutualInfoENN_eq_channelKL_outputPMF]
      exact channelMutualInfoENN_ne_top p_X Q₀
    rw [rdpfDoubleObj_eq_coe d f p_X 0 0 hsP hKL_inf hinf_opt.1, hinf_opt.2,
      ← rdpfDoubleObj_eq_coe d f p_X 0 0 hsP hKL_0 h₀_fin']
    exact h₀_min' Q h
  have hkl_anti := oamJointKL_antitone_of_minimizer hf hf1 hdiff d s_D hsP hp hh₀
    hinf_opt.1 hmin_inf
  have hkl_sub : Tendsto (fun k ↦ channelJointKL p_X Q_inf
      (oamChannelSeq d f p_X s_D s_P h₀ (φ k))) atTop (𝓝 0) := by
    have hsum_eq (k : ℕ) : channelJointKL p_X Q_inf (oamChannelSeq d f p_X s_D s_P h₀ (φ k)) =
        ∑ x : X, ∑ y : X, (p_X x).toReal * (Q_inf x y).toReal *
          Real.log ((Q_inf x y).toReal /
            (oamChannelSeq d f p_X s_D s_P h₀ (φ k) x y).toReal) :=
      (channelJointKL_ne_top_and_eq_sum p_X Q_inf
        (oamChannelSeq_pos hf hf1 hdiff d s_D hsP hp hh₀ (φ k))).2
    simp_rw [hsum_eq]
    rw [show (0 : ℝ) = ∑ _x : X, (0 : ℝ) by simp]
    refine tendsto_sum_univ_real fun x ↦ ?_
    rw [show (0 : ℝ) = ∑ _y : X, (0 : ℝ) by simp]
    refine tendsto_sum_univ_real fun y ↦ ?_
    by_cases hQxy : Q_inf x y = 0
    · simp [hQxy]
    · have hQ_pos := ENNReal.toReal_pos hQxy ((Q_inf x).apply_ne_top y)
      have hlog : Tendsto (fun k ↦ Real.log ((Q_inf x y).toReal /
          (oamChannelSeq d f p_X s_D s_P h₀ (φ k) x y).toReal)) atTop
          (𝓝 (Real.log ((Q_inf x y).toReal / (Q_inf x y).toReal))) :=
        ((Real.continuousAt_log (div_pos hQ_pos hQ_pos).ne').tendsto.comp
          (tendsto_const_nhds.div (hφ_coord x y) hQ_pos.ne'))
      rw [div_self hQ_pos.ne', Real.log_one] at hlog
      simpa using tendsto_const_nhds.mul hlog
  have hkl_tend : Tendsto (fun n ↦ channelJointKL p_X Q_inf
      (oamChannelSeq d f p_X s_D s_P h₀ n)) atTop (𝓝 0) :=
    tendsto_atTop_of_antitone_of_subseq hkl_anti hφ_mono hkl_sub
  have hQ_tend (x y : X) : Tendsto (fun n ↦ (oamChannelSeq d f p_X s_D s_P h₀ n x y).toReal)
      atTop (𝓝 (Q_inf x y).toReal) := by
    have hsq_tend : Tendsto (fun n ↦ ((p_X x).toReal *
        |(Q_inf x y).toReal - (oamChannelSeq d f p_X s_D s_P h₀ n x y).toReal|) ^ 2)
        atTop (𝓝 0) := by
      have hbound (n : ℕ) : ((p_X x).toReal *
          |(Q_inf x y).toReal - (oamChannelSeq d f p_X s_D s_P h₀ n x y).toReal|) ^ 2 ≤
          2 * channelJointKL p_X Q_inf (oamChannelSeq d f p_X s_D s_P h₀ n) := by
        have hinner : (p_X x).toReal *
            |(Q_inf x y).toReal - (oamChannelSeq d f p_X s_D s_P h₀ n x y).toReal| ≤
            ∑ y' : X, (p_X x).toReal *
              |(Q_inf x y').toReal - (oamChannelSeq d f p_X s_D s_P h₀ n x y').toReal| :=
          Finset.single_le_sum (f := fun y' ↦ (p_X x).toReal *
            |(Q_inf x y').toReal - (oamChannelSeq d f p_X s_D s_P h₀ n x y').toReal|)
            (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)) (Finset.mem_univ y)
        have houter : (∑ y' : X, (p_X x).toReal *
            |(Q_inf x y').toReal - (oamChannelSeq d f p_X s_D s_P h₀ n x y').toReal|) ≤
            ∑ x' : X, ∑ y' : X, (p_X x').toReal *
              |(Q_inf x' y').toReal - (oamChannelSeq d f p_X s_D s_P h₀ n x' y').toReal| :=
          Finset.single_le_sum (f := fun x' ↦ ∑ y' : X, (p_X x').toReal *
            |(Q_inf x' y').toReal - (oamChannelSeq d f p_X s_D s_P h₀ n x' y').toReal|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
              mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)) (Finset.mem_univ x)
        have hterm_le := hinner.trans houter
        have hterm_nn : 0 ≤ (p_X x).toReal *
            |(Q_inf x y).toReal - (oamChannelSeq d f p_X s_D s_P h₀ n x y).toReal| :=
          mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)
        have hsum_nn : 0 ≤ ∑ x' : X, ∑ y' : X, (p_X x').toReal *
            |(Q_inf x' y').toReal - (oamChannelSeq d f p_X s_D s_P h₀ n x' y').toReal| :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)
        have hsq_le : ((p_X x).toReal *
            |(Q_inf x y).toReal - (oamChannelSeq d f p_X s_D s_P h₀ n x y).toReal|) ^ 2 ≤
            (∑ x' : X, ∑ y' : X, (p_X x').toReal *
              |(Q_inf x' y').toReal - (oamChannelSeq d f p_X s_D s_P h₀ n x' y').toReal|) ^ 2 :=
          sq_le_sq' (by linarith) hterm_le
        exact hsq_le.trans (channelJointPMF_sum_abs_sq_le_two_mul_channelJointKL p_X Q_inf
          (oamChannelSeq d f p_X s_D s_P h₀ n)
          (channelJointKL_ne_top_and_eq_sum p_X Q_inf
            (oamChannelSeq_pos hf hf1 hdiff d s_D hsP hp hh₀ n)).1)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hkl_tend.const_mul 2) (fun _ ↦ sq_nonneg _) hbound
    have habs_tend : Tendsto (fun n ↦ (p_X x).toReal *
        |(Q_inf x y).toReal - (oamChannelSeq d f p_X s_D s_P h₀ n x y).toReal|)
        atTop (𝓝 0) := by
      have ht := (continuous_sqrt.tendsto 0).comp hsq_tend
      rw [Real.sqrt_zero] at ht
      refine ht.congr fun n ↦ ?_
      dsimp [Function.comp_def]
      exact Real.sqrt_sq (mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))
    have hp_pos := ENNReal.toReal_pos (hp x) (p_X.apply_ne_top x)
    have hdiff_tend : Tendsto (fun n ↦
        |(oamChannelSeq d f p_X s_D s_P h₀ n x y).toReal - (Q_inf x y).toReal|) atTop (𝓝 0) := by
      have ht := (habs_tend.div_const (p_X x).toReal)
      rw [zero_div] at ht
      refine ht.congr fun n ↦ ?_
      rw [mul_div_cancel_left₀ _ hp_pos.ne', abs_sub_comm]
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hdiff_tend)
  have hh_succ_tend (y : X) :
      Tendsto (fun n ↦ (oamMarginalSeq d f p_X s_D s_P h₀ (n + 1) y).toReal)
        atTop (𝓝 (h_inf y).toReal) := by
    have heq (n : ℕ) : (oamMarginalSeq d f p_X s_D s_P h₀ (n + 1) y).toReal =
        ∑ x : X, (p_X x).toReal * (oamChannelSeq d f p_X s_D s_P h₀ n x y).toReal := by
      rw [← channelOutputPMF_oamChannelSeq hf hf1 hdiff d s_D hsP hp hh₀ n,
        toReal_channelOutputPMF_apply]
    simp_rw [heq]; dsimp [h_inf]; rw [toReal_channelOutputPMF_apply]
    exact tendsto_sum_univ_real fun x ↦ tendsto_const_nhds.mul (hQ_tend x y)
  have hh_tend (y : X) :
      Tendsto (fun n ↦ (oamMarginalSeq d f p_X s_D s_P h₀ n y).toReal)
        atTop (𝓝 (h_inf y).toReal) := (tendsto_add_atTop_iff_nat 1).mp (hh_succ_tend y)
  have hW_tend : Tendsto WSeq atTop (𝓝 W_inf) := by
    rw [tendsto_pi_nhds]; intro x; rw [tendsto_pi_nhds]; intro y
    dsimp [WSeq]; rw [← hQ_inf_toReal x y]; exact hQ_tend x y
  have hdist_tend : Tendsto (fun n ↦ expectedDistortion p_X
      (oamChannelSeq d f p_X s_D s_P h₀ n) d) atTop (𝓝 (expectedDistortion p_X Q_inf d)) := by
    have ht := (hdist_cont.tendsto W_inf).comp hW_tend
    rw [show distFn W_inf = expectedDistortion p_X Q_inf d by
      dsimp [distFn]; simp_rw [← hQ_inf_toReal]; exact (expectedDistortion_def ..).symm] at ht
    exact ht.congr fun n ↦ by
      dsimp [Function.comp_def, distFn]; exact (expectedDistortion_def ..).symm
  have hfdiv_tend : Tendsto (fun n ↦ pmfFDiv f p_X (channelOutputPMF p_X
        (oamChannelSeq d f p_X s_D s_P h₀ n))) atTop (𝓝 (pmfFDiv f p_X h_inf)) :=
    tendsto_pmfFDiv_of_tendsto hf hf1 hp fun y ↦ (hh_succ_tend y).congr fun n ↦ by
      rw [channelOutputPMF_oamChannelSeq hf hf1 hdiff d s_D hsP hp hh₀ n]
  have hmi_tend : Tendsto (fun n ↦ channelMutualInfoNat p_X
      (oamChannelSeq d f p_X s_D s_P h₀ n)) atTop (𝓝 (channelMutualInfoNat p_X Q_inf)) := by
    have ht := (hmi_cont.tendsto W_inf).comp hW_tend
    rw [show miFn W_inf = channelMutualInfoNat p_X Q_inf by
      dsimp [miFn]; simp_rw [← hQ_inf_toReal]
      exact (channelMutualInfoNat_eq_negMulLog' p_X Q_inf).symm] at ht
    exact ht.congr fun n ↦ by
      dsimp [Function.comp_def, miFn]; exact (channelMutualInfoNat_eq_negMulLog' ..).symm
  exact ⟨Q_inf, hinf_opt.1, hmin_inf, hQ_tend, hh_tend, hdist_tend, hfdiv_tend, hmi_tend⟩

/-- **Theorem `\ref{th:OAM}` (`main.tex` lines 358–364)**:
Under `0 ≤ s_D`, `0 ≤ s_P`, nondegeneracy `0 < s_P ∨ fRecessionSlope f ≠ ⊤` (preventing
`⊤`-totalization of real-valued `pmfFDivReal` at boundary marginals), full-support `p_X` and
initial prior `h₀`, the OAM iterates converge to an optimal point `(Q_inf, h_inf)` with
$D(Q^{(n+1)}) \to D_s$, $P(Q^{(n+1)}) \to P_s$ (both in `ℝ≥0∞` and `ℝ`), and
$I(p_X, Q^{(n+1)}) \to R(D_s, P_s)$. -/
theorem th_OAM {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hdiff : DifferentiableOn ℝ f (Set.Ioi 0)) (d : X → X → ℝ) {s_D s_P : ℝ} (hsD : 0 ≤ s_D)
    (hsP : 0 ≤ s_P) (hs_nondeg : 0 < s_P ∨ fRecessionSlope f ≠ ⊤) {p_X h₀ : PMF X}
    (hp : ∀ x, p_X x ≠ 0) (hh₀ : ∀ y, h₀ y ≠ 0) :
    ∃ Q_inf : DiscreteChannel X X,
      let h_inf := channelOutputPMF p_X Q_inf
      let D_s := expectedDistortion p_X Q_inf d
      let P_s := pmfFDivReal f p_X h_inf
      pmfFDiv f p_X h_inf ≠ ⊤ ∧
      Q_inf ∈ rdpfFeasibleSet p_X d (pmfFDiv f) D_s P_s ∧
      channelMutualInfoNat p_X Q_inf = rdpfReal p_X d (pmfFDiv f) D_s P_s ∧
      (∀ x y, Tendsto (fun n ↦ (oamChannelSeq d f p_X s_D s_P h₀ n x y).toReal) atTop
        (𝓝 (Q_inf x y).toReal)) ∧
      (∀ y, Tendsto (fun n ↦ (oamMarginalSeq d f p_X s_D s_P h₀ n y).toReal) atTop
        (𝓝 (h_inf y).toReal)) ∧
      Tendsto (fun n ↦ expectedDistortion p_X (oamChannelSeq d f p_X s_D s_P h₀ n) d) atTop
        (𝓝 D_s) ∧
      Tendsto (fun n ↦ pmfFDiv f p_X (channelOutputPMF p_X
          (oamChannelSeq d f p_X s_D s_P h₀ n))) atTop (𝓝 (pmfFDiv f p_X h_inf)) ∧
      Tendsto (fun n ↦ pmfFDivReal f p_X (channelOutputPMF p_X
          (oamChannelSeq d f p_X s_D s_P h₀ n))) atTop (𝓝 P_s) ∧
      Tendsto (fun n ↦ channelMutualInfoNat p_X (oamChannelSeq d f p_X s_D s_P h₀ n)) atTop
        (𝓝 (rdpfReal p_X d (pmfFDiv f) D_s P_s)) := by
  obtain ⟨Q_inf, hfin_prod, hmin, hQ_tend, hh_tend, hdist_tend, hfdiv_tend, hmi_tend⟩ :=
    oam_full_convergence hf hf1 hdiff d s_D hsP hp hh₀
  set h_inf := channelOutputPMF p_X Q_inf
  set D_s := expectedDistortion p_X Q_inf d
  set P_s := pmfFDivReal f p_X h_inf
  have hdiv_fin : pmfFDiv f p_X h_inf ≠ ⊤ := by
    rcases hs_nondeg with hsP_pos | hrec
    · exact fun htop ↦
        hfin_prod (by rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hsP_pos).ne'])
    · exact pmfFDiv_ne_top_of_fRecessionSlope_ne_top hf hf1 hp hrec h_inf
  obtain ⟨_, hfeas, hrdpf_eq, _, _⟩ := rdpfReal_eq_doubleMin d f 0 0 hsD hsP hmin hdiv_fin
  have hfdiv_real_tend : Tendsto (fun n ↦ pmfFDivReal f p_X
      (channelOutputPMF p_X (oamChannelSeq d f p_X s_D s_P h₀ n))) atTop (𝓝 P_s) := by
    dsimp [P_s]; simp_rw [pmfFDivReal_def]
    exact ((ENNReal.tendsto_toReal hdiv_fin).comp hfdiv_tend).congr fun _ ↦ rfl
  exact ⟨Q_inf, hdiv_fin, hfeas, hrdpf_eq.symm, hQ_tend, hh_tend, hdist_tend, hfdiv_tend,
    hfdiv_real_tend, hrdpf_eq.symm ▸ hmi_tend⟩

end OAMConvergenceMain

end Papers.arxiv_2408_15015
end
