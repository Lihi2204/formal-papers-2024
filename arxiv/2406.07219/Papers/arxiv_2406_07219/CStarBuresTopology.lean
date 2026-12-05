module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konrad Aguilar, Karina Behera, Tron Omland,
   Nicole Wu, "On the Bures metric, C*-norm, and the quantum metric", arXiv:2406.07219,
   https://arxiv.org/abs/2406.07219v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorAlgebras.QuantumMetric.BuresMetric

import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Comparison of $C^*$-Norm and Bures Metric Topologies

This module formalizes Section 2 of Aguilar, Behera, Omland, and Wu
(`arXiv:2406.07219`):

* `cfc_tendsto_of_tendsto_nonneg`: continuity of continuous
  functional calculus along norm-bounded positive sequences via uniform polynomial approximation.
* `tendsto_cstarAbs_of_tendsto_nonneg`: $C^*$-norm continuity of
  the modulus $|x| = \sqrt{x^* x}$ along sequences converging to a positive element.
* `tendsto_buresMetric_of_tendsto_norm`: $C^*$-norm convergence in
  $D_\tau(A)$ implies convergence in the Bures metric $d_B^\tau$.
* `cstarTopology_le_buresTopology` and `continuous_id_cstar_to_bures`:
  the topology on $D_\tau(A)$ induced by the $C^*$-norm metric $d_A$ is finer than the topology
  induced by the Bures metric $d_B^\tau$.

## Main declarations

* `Papers.arxiv_2406_07219.cfc_tendsto_of_tendsto_nonneg`
* `Papers.arxiv_2406_07219.tendsto_cstarAbs_of_tendsto_nonneg`
* `Papers.arxiv_2406_07219.tendsto_buresMetric_of_tendsto_norm_of_isTracial`
* `Papers.arxiv_2406_07219.tendsto_buresMetric_of_tendsto_norm`
* `Papers.arxiv_2406_07219.continuous_id_cstar_to_bures`
* `Papers.arxiv_2406_07219.cstarTopology_le_buresTopology`

## Source correspondence

* `main.tex`: `\label{s:c*-bures}`,
  `\label{c:c*-norm-finer}`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ComplexOrder NNReal Topology Polynomial
open Filter CStarAlgebra PositiveLinearMap PaperLib.CStarAlgebra PaperLib.PositiveLinearMap

/-- Compatibility alias for `PaperLib.PositiveLinearMap.IsTracial`. -/
abbrev _root_.PositiveLinearMap.IsTracial {A : Type*} [NonUnitalSemiring A] [PartialOrder A]
    [Module ℂ A] (τ : A →ₚ[ℂ] ℂ) : Prop :=
  PaperLib.PositiveLinearMap.IsTracial τ

/-- Compatibility alias for `PaperLib.PositiveLinearMap.IsTracialState.isTracial`. -/
theorem _root_.PositiveLinearMap.IsTracialState.isTracial {A : Type*} [Semiring A]
    [PartialOrder A] [Module ℂ A] {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) :
    PaperLib.PositiveLinearMap.IsTracial τ :=
  PaperLib.PositiveLinearMap.IsTracialState.isTracial hτ

namespace Papers.arxiv_2406_07219

section FunctionalCalculusSequential

variable {A : Type*} [CStarAlgebra A]

private lemma continuous_aeval_real_polynomial (p : ℝ[X]) :
    Continuous (fun a : A ↦ Polynomial.aeval a p) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    have h : (fun a : A ↦ Polynomial.aeval a (p + q)) =
        fun a ↦ Polynomial.aeval a p + Polynomial.aeval a q :=
      funext fun a ↦ map_add _ _ _
    rw [h]
    exact ihp.add ihq
  | monomial n r =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact continuous_const.smul (continuous_pow n)

end FunctionalCalculusSequential

section FunctionalCalculusBounded

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Continuity of continuous functional calculus along norm-bounded positive sequences:
if `(x_n)` is a sequence in `A_+` converging in $C^*$-norm to `x ∈ A_+` with `‖x_n‖ ≤ r` and
`‖x‖ ≤ r`, and `f : ℝ → ℝ` is continuous on `[0, r]`, then `(cfc f (x_n))` converges to `cfc f x`
in $C^*$-norm. -/
theorem cfc_tendsto_of_tendsto_nonneg {x_seq : ℕ → A} {x : A} {r : ℝ}
    (hx_nonneg : ∀ n : ℕ, 0 ≤ x_seq n) (hx0_nonneg : 0 ≤ x)
    (hx_bound : ∀ n : ℕ, ‖x_seq n‖ ≤ r) (hx0_bound : ‖x‖ ≤ r)
    (hlim : Tendsto x_seq atTop (𝓝 x)) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 r)) :
    Tendsto (fun n : ℕ ↦ cfc f (x_seq n)) atTop (𝓝 (cfc f x)) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · have heq : (fun n : ℕ ↦ cfc f (x_seq n)) = fun _ ↦ cfc f x :=
      funext fun _ ↦ Subsingleton.elim _ _
    rw [heq]
    exact tendsto_const_nhds
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 r f hf (ε / 3) (by positivity)
  have hpoly_lim : Tendsto (fun n : ℕ ↦ Polynomial.aeval (x_seq n) p)
      atTop (𝓝 (Polynomial.aeval x p)) :=
    (continuous_aeval_real_polynomial p).continuousAt.tendsto.comp hlim
  rw [Metric.tendsto_atTop] at hpoly_lim
  obtain ⟨N', hN'⟩ := hpoly_lim (ε / 3) (by positivity)
  refine ⟨N', fun n hn ↦ ?_⟩
  have hspec_n : ∀ t ∈ spectrum ℝ (x_seq n), t ∈ Set.Icc 0 r := fun t ht ↦
    ⟨spectrum_nonneg_of_nonneg (hx_nonneg n) ht,
      (Real.le_norm_self t).trans ((spectrum.norm_le_norm_of_mem ht).trans (hx_bound n))⟩
  have hspec_0 : ∀ t ∈ spectrum ℝ x, t ∈ Set.Icc 0 r := fun t ht ↦
    ⟨spectrum_nonneg_of_nonneg hx0_nonneg ht,
      (Real.le_norm_self t).trans ((spectrum.norm_le_norm_of_mem ht).trans hx0_bound)⟩
  have h1 : ‖cfc f (x_seq n) - Polynomial.aeval (x_seq n) p‖ ≤ ε / 3 := by
    rw [← cfc_polynomial p (x_seq n),
      ← cfc_sub f (fun t ↦ p.eval t) (x_seq n)
        (hf.mono fun t ht ↦ hspec_n t ht) p.continuous.continuousOn]
    refine norm_cfc_le (by positivity) fun t ht ↦ ?_
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact (hp t (hspec_n t ht)).le
  have h2 : ‖Polynomial.aeval x p - cfc f x‖ ≤ ε / 3 := by
    rw [← cfc_polynomial p x,
      ← cfc_sub (fun t ↦ p.eval t) f x
        p.continuous.continuousOn (hf.mono fun t ht ↦ hspec_0 t ht)]
    refine norm_cfc_le (by positivity) fun t ht ↦ ?_
    rw [Real.norm_eq_abs]
    exact (hp t (hspec_0 t ht)).le
  have h3 : ‖Polynomial.aeval (x_seq n) p - Polynomial.aeval x p‖ < ε / 3 := by
    simpa [dist_eq_norm] using hN' n hn
  rw [dist_eq_norm]
  calc ‖cfc f (x_seq n) - cfc f x‖
    _ = ‖(cfc f (x_seq n) - Polynomial.aeval (x_seq n) p) +
          (Polynomial.aeval (x_seq n) p - Polynomial.aeval x p) +
          (Polynomial.aeval x p - cfc f x)‖ := by abel_nf
    _ ≤ ‖(cfc f (x_seq n) - Polynomial.aeval (x_seq n) p) +
          (Polynomial.aeval (x_seq n) p - Polynomial.aeval x p)‖ +
          ‖Polynomial.aeval x p - cfc f x‖ := norm_add_le _ _
    _ ≤ ‖cfc f (x_seq n) - Polynomial.aeval (x_seq n) p‖ +
          ‖Polynomial.aeval (x_seq n) p - Polynomial.aeval x p‖ +
          ‖Polynomial.aeval x p - cfc f x‖ := by gcongr; exact norm_add_le _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

private lemma exists_norm_le_of_tendsto {X : Type*} [SeminormedAddCommGroup X]
    {u : ℕ → X} {x : X} (hu : Tendsto u atTop (𝓝 x)) :
    ∃ R : ℝ, ∀ n : ℕ, ‖u n‖ ≤ R := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu 1 zero_lt_one
  let s := Finset.range (N + 1)
  have hs : s.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
  refine ⟨max (‖x‖ + 1) (s.sup' hs fun k ↦ ‖u k‖), fun n ↦ ?_⟩
  by_cases hn : N ≤ n
  · have hdist : ‖u n - x‖ < 1 := by simpa [dist_eq_norm] using hN n hn
    exact (by linarith [norm_sub_norm_le (u n) x] : ‖u n‖ ≤ ‖x‖ + 1).trans (le_max_left _ _)
  · push Not at hn
    have hmem : n ∈ s := Finset.mem_range.mpr (Nat.lt_succ_of_lt hn)
    exact (Finset.le_sup' (fun k ↦ ‖u k‖) hmem).trans (le_max_right _ _)

/-- Continuity of the $C^*$-algebraic modulus along sequences converging to a positive element:
if `(x_n)` converges in $C^*$-norm to `x ∈ A_+`, then `(cstarAbs (x_n))` converges in $C^*$-norm to
`cstarAbs x`. -/
theorem tendsto_cstarAbs_of_tendsto_nonneg {x_seq : ℕ → A} {x : A}
    (_hx : 0 ≤ x) (hlim : Tendsto x_seq atTop (𝓝 x)) :
    Tendsto (fun n : ℕ ↦ cstarAbs (x_seq n)) atTop (𝓝 (cstarAbs x)) := by
  let a_seq : ℕ → A := fun n ↦ star (x_seq n) * x_seq n
  let a : A := star x * x
  have ha_lim : Tendsto a_seq atTop (𝓝 a) :=
    (hlim.star).mul hlim
  obtain ⟨R₀, hR₀⟩ := exists_norm_le_of_tendsto ha_lim
  let r : ℝ := max (max R₀ ‖a‖) 0
  have hr_n : ∀ n : ℕ, ‖a_seq n‖ ≤ r := fun n ↦
    (hR₀ n).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hr_0 : ‖a‖ ≤ r :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hcfc := cfc_tendsto_of_tendsto_nonneg
    (fun n ↦ star_mul_self_nonneg (x_seq n)) (star_mul_self_nonneg x)
    hr_n hr_0 ha_lim Real.continuous_sqrt.continuousOn
  have heq_n : (fun n : ℕ ↦ cfc Real.sqrt (a_seq n)) = fun n ↦ cstarAbs (x_seq n) := by
    ext n
    rw [cstarAbs_def, CFC.sqrt_eq_real_sqrt _ (star_mul_self_nonneg (x_seq n)),
      cfcₙ_eq_cfc (hf0 := Real.sqrt_zero)]
  have heq_0 : cfc Real.sqrt a = cstarAbs x := by
    rw [cstarAbs_def, CFC.sqrt_eq_real_sqrt _ (star_mul_self_nonneg x),
      cfcₙ_eq_cfc (hf0 := Real.sqrt_zero)]
  rwa [heq_n, heq_0] at hcfc

end FunctionalCalculusBounded

section BuresConvergence

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Sequential convergence from $C^*$-norm to Bures metric for any faithful trace: if `(x_n)` in
`densitySpace A τ` converges in $C^*$-norm to `x ∈ densitySpace A τ`, then `(x_n)` converges to `x`
with respect to the Bures metric `buresMetricSpace hτ hfaith`. -/
theorem tendsto_buresMetric_of_tendsto_norm_of_isTracial {τ : A →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracial) (hfaith : τ.IsFaithful)
    {x_seq : ℕ → densitySpace A τ} {x : densitySpace A τ}
    (hlim : Tendsto (fun n : ℕ ↦ (x_seq n : A)) atTop (𝓝 (x : A))) :
    @Tendsto ℕ (densitySpace A τ) x_seq atTop
      (@nhds (densitySpace A τ)
        (buresMetricSpace hτ hfaith).toUniformSpace.toTopologicalSpace x) := by
  obtain ⟨R₀, hR₀⟩ := exists_norm_le_of_tendsto hlim
  let r : ℝ := max (max R₀ ‖(x : A)‖) 0
  have hr_n : ∀ n : ℕ, ‖(x_seq n : A)‖ ≤ r := fun n ↦
    (hR₀ n).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hr_0 : ‖(x : A)‖ ≤ r :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hsqrt_cfc := cfc_tendsto_of_tendsto_nonneg
    (fun n ↦ (x_seq n).2.1) x.2.1 hr_n hr_0 hlim Real.continuous_sqrt.continuousOn
  have hsqrt_lim : Tendsto (fun n : ℕ ↦ CFC.sqrt (x_seq n : A)) atTop (𝓝 (CFC.sqrt (x : A))) := by
    have heq_n : (fun n : ℕ ↦ cfc Real.sqrt (x_seq n : A)) = fun n ↦ CFC.sqrt (x_seq n : A) := by
      ext n
      rw [CFC.sqrt_eq_real_sqrt _ (x_seq n).2.1, cfcₙ_eq_cfc (hf0 := Real.sqrt_zero)]
    have heq_0 : cfc Real.sqrt (x : A) = CFC.sqrt (x : A) := by
      rw [CFC.sqrt_eq_real_sqrt _ x.2.1, cfcₙ_eq_cfc (hf0 := Real.sqrt_zero)]
    rwa [heq_n, heq_0] at hsqrt_cfc
  have hprod_lim : Tendsto (fun n : ℕ ↦ CFC.sqrt (x_seq n : A) * CFC.sqrt (x : A))
      atTop (𝓝 (x : A)) := by
    have hmul : Tendsto (fun n : ℕ ↦ CFC.sqrt (x_seq n : A) * CFC.sqrt (x : A))
        atTop (𝓝 (CFC.sqrt (x : A) * CFC.sqrt (x : A))) :=
      hsqrt_lim.mul tendsto_const_nhds
    rwa [CFC.sqrt_mul_sqrt_self (x : A) x.2.1] at hmul
  have habs_lim : Tendsto (fun n : ℕ ↦ cstarAbs (CFC.sqrt (x_seq n : A) * CFC.sqrt (x : A)))
      atTop (𝓝 (x : A)) := by
    have habs := tendsto_cstarAbs_of_tendsto_nonneg x.2.1 hprod_lim
    rwa [cstarAbs_of_nonneg x.2.1] at habs
  have hτ_cont : Continuous (τ : A → ℂ) :=
    (PositiveContinuousLinearMap.ofClass τ).toContinuousLinearMap.continuous
  have hτ_lim : Tendsto (fun n : ℕ ↦ τ (cstarAbs (CFC.sqrt (x_seq n : A) * CFC.sqrt (x : A))))
      atTop (𝓝 1) := by
    have h1 := hτ_cont.continuousAt.tendsto.comp habs_lim
    rwa [x.2.2] at h1
  have hfid_lim : Tendsto (fun n : ℕ ↦ buresFidelity τ (x_seq n : A) (x : A))
      atTop (𝓝 1) := by
    have hre := Complex.continuous_re.continuousAt.tendsto.comp hτ_lim
    simp only [buresFidelity_def]
    exact hre
  have hdist_lim : Tendsto (fun n : ℕ ↦ buresDist τ (x_seq n) x) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n : ℕ ↦ 1 - buresFidelity τ (x_seq n : A) (x : A)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hfid_lim
    have hsq := Real.continuous_sqrt.continuousAt.tendsto.comp hsub
    rw [Real.sqrt_zero] at hsq
    simp only [buresDist_def]
    exact hsq
  rw [@Metric.tendsto_nhds (densitySpace A τ) _ (buresMetricSpace hτ hfaith).toPseudoMetricSpace]
  intro ε hε
  rw [Metric.tendsto_atTop] at hdist_lim
  obtain ⟨N, hN⟩ := hdist_lim ε hε
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn ↦ ?_⟩
  have h := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (buresDist_nonneg τ (x_seq n) x)] at h
  exact h

/-- Main convergence theorem: let `A` be a unital $C^*$-algebra and `τ`
a faithful tracial state. If `(x_n)` in `densitySpace A τ` converges in $C^*$-norm to
`x ∈ densitySpace A τ`, then `(x_n)` converges to `x` with respect to the Bures metric. -/
theorem tendsto_buresMetric_of_tendsto_norm {τ : A →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful)
    {x_seq : ℕ → densitySpace A τ} {x : densitySpace A τ}
    (hlim : Tendsto (fun n : ℕ ↦ (x_seq n : A)) atTop (𝓝 (x : A))) :
    @Tendsto ℕ (densitySpace A τ) x_seq atTop
      (@nhds (densitySpace A τ)
        (buresMetricSpace hτ.isTracial hfaith).toUniformSpace.toTopologicalSpace x) :=
  tendsto_buresMetric_of_tendsto_norm_of_isTracial hτ.isTracial hfaith hlim

/-- Continuity of the identity map from the $C^*$-norm subspace topology on `densitySpace A τ` to
the Bures metric topology. -/
theorem continuous_id_cstar_to_bures_of_isTracial {τ : A →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracial) (hfaith : τ.IsFaithful) :
    @Continuous (densitySpace A τ) (densitySpace A τ)
      (inferInstance : TopologicalSpace (densitySpace A τ))
      (buresMetricSpace hτ hfaith).toUniformSpace.toTopologicalSpace id := by
  have : FirstCountableTopology (densitySpace A τ) :=
    UniformSpace.firstCountableTopology (densitySpace A τ)
  have hseq : @SeqContinuous (densitySpace A τ) (densitySpace A τ)
      instTopologicalSpaceSubtype
      (buresMetricSpace hτ hfaith).toUniformSpace.toTopologicalSpace id := fun x_seq x hlim ↦ by
    have hval : Tendsto (fun n : ℕ ↦ (x_seq n : A)) atTop (𝓝 (x : A)) :=
      (@continuous_subtype_val A _ (fun a : A ↦ a ∈ densitySpace A τ)).continuousAt.tendsto.comp
        hlim
    exact tendsto_buresMetric_of_tendsto_norm_of_isTracial hτ hfaith hval
  exact @SeqContinuous.continuous (densitySpace A τ) (densitySpace A τ)
    instTopologicalSpaceSubtype
    (buresMetricSpace hτ hfaith).toUniformSpace.toTopologicalSpace _ id hseq

/-- Topology comparison: for a unital $C^*$-algebra `A` and a
faithful tracial state `τ`, the topology on `densitySpace A τ` induced by the $C^*$-norm metric
is finer than (`≤` in Lean's `TopologicalSpace` order) the topology induced by the Bures
metric. -/
theorem cstarTopology_le_buresTopology {τ : A →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful) :
    (inferInstance : TopologicalSpace (densitySpace A τ)) ≤
      (buresMetricSpace hτ.isTracial hfaith).toUniformSpace.toTopologicalSpace :=
  (@continuous_id_iff_le (densitySpace A τ)
    (inferInstance : TopologicalSpace (densitySpace A τ))
    (buresMetricSpace hτ.isTracial hfaith).toUniformSpace.toTopologicalSpace).mp
    (continuous_id_cstar_to_bures_of_isTracial hτ.isTracial hfaith)

/-- Continuity of the identity map from the $C^*$-norm subspace topology on `densitySpace A τ` to
the Bures metric topology for a faithful tracial state `τ`. -/
theorem continuous_id_cstar_to_bures {τ : A →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful) :
    @Continuous (densitySpace A τ) (densitySpace A τ)
      (inferInstance : TopologicalSpace (densitySpace A τ))
      (buresMetricSpace hτ.isTracial hfaith).toUniformSpace.toTopologicalSpace id :=
  continuous_id_cstar_to_bures_of_isTracial hτ.isTracial hfaith

end BuresConvergence

end Papers.arxiv_2406_07219
