module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xian Yu, Minheng Xiao, Lei Ying, "On the
   Approximation and Convergence of Distributional Policy Gradient Algorithms for Risk-Sensitive
   Reinforcement Learning", arXiv:2405.14749 (v3), https://arxiv.org/abs/2405.14749. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14749.CategoricalApprox

/-!
# Distributional Bellman Operator, Contractions, and Fixed-Point Equations (`arXiv:2405.14749v3`)

Bridge results connecting `FiniteMDP`, `actionReturnMeasure`, and `stateReturnMeasure` with
`ProbabilityTheory.distReturnLaw`, `ProbabilityTheory.distStateLaw`, and
`ProbabilityTheory.distBellmanOp` (`arXiv:2405.14749v3`, Section 2.3 and Appendix B):

1. Function-level and pointwise bridges `actionReturnMeasure_eq_distReturnLaw_fn` and
   `actionReturnMeasure_eq_distReturnLaw_apply`, plus mixture decompositions of
   `stateReturnMeasure`.
2. Explicit affine-pushforward expansion `distBellmanOp_eq_sum_affinePushforward`, $p$-Wasserstein
   $\gamma$-contraction (`1 ≤ p`, extended and real-valued), and Cramér $\sqrt{\gamma}$-contraction
   of `distBellmanOp` (`prop:DistBellmanOperatorContractionMapping`).
3. Both forms of the distributional Bellman equation (`lemma:DistBellmanEq`), uniqueness among
   finite-first-moment fixed points, and the first-moment identity
   `integral_actionReturnMeasure_eq`.

## Main declarations

- `Papers.«arxiv-2405.14749».actionReturnMeasure_eq_distReturnLaw_fn`,
  `Papers.«arxiv-2405.14749».actionReturnMeasure_eq_distReturnLaw_apply`,
  `Papers.«arxiv-2405.14749».stateReturnMeasure_eq_sum_actionReturnMeasure`,
  `Papers.«arxiv-2405.14749».stateReturnMeasure_eq_sum_ofReal_actionReturnMeasure`.
- `Papers.«arxiv-2405.14749».distBellmanOp_eq_sum_affinePushforward`,
  `Papers.«arxiv-2405.14749».distBellmanOp_wasserstein_contraction`,
  `Papers.«arxiv-2405.14749».distBellmanOp_wasserstein_one_contraction`,
  `Papers.«arxiv-2405.14749».distBellmanOp_wassersteinDist_contraction`,
  `Papers.«arxiv-2405.14749».distBellmanOp_cramer_contraction`.
- `Papers.«arxiv-2405.14749».actionReturnMeasure_bellman_eq_double_sum`,
  `Papers.«arxiv-2405.14749».actionReturnMeasure_bellman_eq_state`,
  `Papers.«arxiv-2405.14749».actionReturnMeasure_bellman_eq_sum_ofReal`,
  `Papers.«arxiv-2405.14749».actionReturnMeasure_unique`,
  `Papers.«arxiv-2405.14749».integral_actionReturnMeasure_eq`.

## Source correspondence

Corresponds to `root.tex` (`arXiv:2405.14749v3`): Section 2.3
(`root.tex:236–271`) and Appendix B (`root.tex:767–782`, `def:Dist_Bellman_Operator`,
`def:Wasserstein`, `prop:DistBellmanOperatorContractionMapping`, `lemma:DistBellmanEq`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_14749

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology Papers.arxiv_2405_14749

universe u

section DistributionalBellmanBridge

private lemma pmf_sum_smul_eq_ofReal' {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (w : PMF ι) (μ : ι → Measure α) :
    ∑ i : ι, w i • μ i = ∑ i : ι, ENNReal.ofReal (w i).toReal • μ i :=
  Finset.sum_congr rfl fun i _ ↦ by rw [ENNReal.ofReal_toReal (w.apply_ne_top i)]

section ContractionIdentities

variable {S A : Type u} [Fintype S] [Fintype A]

/-- Explicit formula matching `def:Dist_Bellman_Operator` (`root.tex:241–243`) using
`affinePushforward`. -/
theorem distBellmanOp_eq_sum_affinePushforward (M : FiniteMDP S A) (π : S → PMF A)
    (η : S × A → Measure ℝ) (s : S) (a : A) :
    distBellmanOp M.trans M.cost M.gamma π η (s, a) =
      ∑ s' : S, M.trans s a s' • ∑ a' : A, π s' a' •
        affinePushforward (M.cost s a) M.gamma (η (s', a')) := by
  rw [distBellmanOp_apply]
  refine Finset.sum_congr rfl fun s' _ ↦ congrArg (M.trans s a s' • ·) ?_
  refine Finset.sum_congr rfl fun a' _ ↦ congrArg (π s' a' • ·) ?_
  rw [affinePushforward_def]
  congr 1; funext z
  exact (affineBootstrap_apply (M.cost s a) M.gamma z).symm

/-- **Contraction mapping in `p`-Wasserstein (`prop:DistBellmanOperatorContractionMapping`,
`1 ≤ p`, extended metric)**: `distBellmanOp` is a `γ`-contraction in `supWassersteinEDist p`. -/
theorem distBellmanOp_wasserstein_contraction {p : ℝ≥0∞} (hp : 1 ≤ p) (M : FiniteMDP S A)
    (π : S → PMF A) (η ν : S × A → Measure ℝ)
    [∀ sa, IsProbabilityMeasure (η sa)] [∀ sa, IsProbabilityMeasure (ν sa)] :
    supWassersteinEDist p (distBellmanOp M.trans M.cost M.gamma π η)
        (distBellmanOp M.trans M.cost M.gamma π ν) ≤
      ENNReal.ofReal M.gamma * supWassersteinEDist p η ν :=
  supWassersteinEDist_distBellmanOp_le hp M.trans M.cost M.gamma_nonneg π η ν

/-- **Contraction mapping in `1`-Wasserstein** (`p = 1` specialization). -/
theorem distBellmanOp_wasserstein_one_contraction (M : FiniteMDP S A) (π : S → PMF A)
    (η ν : S × A → Measure ℝ)
    [∀ sa, IsProbabilityMeasure (η sa)] [∀ sa, IsProbabilityMeasure (ν sa)] :
    supWassersteinEDist 1 (distBellmanOp M.trans M.cost M.gamma π η)
        (distBellmanOp M.trans M.cost M.gamma π ν) ≤
      ENNReal.ofReal M.gamma * supWassersteinEDist 1 η ν :=
  distBellmanOp_wasserstein_contraction le_rfl M π η ν

/-- **Real-valued `p`-Wasserstein `γ`-contraction** when `supWassersteinEDist p η ν < ⊤`. -/
theorem distBellmanOp_wassersteinDist_contraction {p : ℝ≥0∞} (hp : 1 ≤ p) (M : FiniteMDP S A)
    (π : S → PMF A) {η ν : S × A → Measure ℝ}
    [∀ sa, IsProbabilityMeasure (η sa)] [∀ sa, IsProbabilityMeasure (ν sa)]
    (hfin : supWassersteinEDist p η ν ≠ ⊤) :
    (supWassersteinEDist p (distBellmanOp M.trans M.cost M.gamma π η)
        (distBellmanOp M.trans M.cost M.gamma π ν)).toReal ≤
      M.gamma * (supWassersteinEDist p η ν).toReal := by
  have hle := distBellmanOp_wasserstein_contraction hp M π η ν
  have hne : ENNReal.ofReal M.gamma * supWassersteinEDist p η ν ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  have hr := ENNReal.toReal_mono hne hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal M.gamma_nonneg] at hr

/-- **Cramér `√γ`-contraction of `distBellmanOp`** on `[M.zMin, M.zMax]`. -/
theorem distBellmanOp_cramer_contraction (M : FiniteMDP S A) (π : S → PMF A)
    {η ν : S × A → Measure ℝ}
    [∀ sa, IsProbabilityMeasure (η sa)] [∀ sa, IsProbabilityMeasure (ν sa)]
    (hη : ∀ sa, η sa (Set.Icc M.zMin M.zMax)ᶜ = 0)
    (hν : ∀ sa, ν sa (Set.Icc M.zMin M.zMax)ᶜ = 0) :
    supCramerDist (distBellmanOp M.trans M.cost M.gamma π η)
        (distBellmanOp M.trans M.cost M.gamma π ν) ≤
      Real.sqrt M.gamma * supCramerDist η ν :=
  supCramerDist_distBellmanOp_le_of_compl_Icc_eq_zero M.trans M.cost M.gamma_nonneg π hη hν

end ContractionIdentities

section BellmanEquations

variable {S A : Type u} [Fintype S] [Fintype A] [MeasurableSpace S] [MeasurableSpace A]
  [MeasurableSingletonClass S] [MeasurableSingletonClass A]

/-- Function-level bridge identifying `fun sa ↦ actionReturnMeasure M π sa.1 sa.2` with
`ProbabilityTheory.distReturnLaw M.trans M.cost M.gamma π`. -/
theorem actionReturnMeasure_eq_distReturnLaw_fn (M : FiniteMDP S A) (π : S → PMF A) :
    (fun sa : S × A ↦ actionReturnMeasure M π sa.1 sa.2) =
      distReturnLaw M.trans M.cost M.gamma π :=
  funext fun sa ↦ actionReturnMeasure_eq_distReturnLaw M π sa.1 sa.2

/-- Pointwise identification `actionReturnMeasure M π s a = distReturnLaw ... (s, a)`. -/
theorem actionReturnMeasure_eq_distReturnLaw_apply (M : FiniteMDP S A) (π : S → PMF A)
    (s : S) (a : A) :
    actionReturnMeasure M π s a = distReturnLaw M.trans M.cost M.gamma π (s, a) :=
  actionReturnMeasure_eq_distReturnLaw M π s a

/-- Mixture representation `η^s = ∑ a, π(a ∣ s) • η^(s, a)`. -/
theorem stateReturnMeasure_eq_sum_actionReturnMeasure (M : FiniteMDP S A) (π : S → PMF A)
    (s : S) :
    stateReturnMeasure M π s = ∑ a : A, π s a • actionReturnMeasure M π s a := by
  rw [stateReturnMeasure_eq_distStateLaw, distStateLaw_apply]

/-- `ENNReal.ofReal`-weighted mixture representation of `stateReturnMeasure`. -/
theorem stateReturnMeasure_eq_sum_ofReal_actionReturnMeasure (M : FiniteMDP S A)
    (π : S → PMF A) (s : S) :
    stateReturnMeasure M π s =
      ∑ a : A, ENNReal.ofReal (π s a).toReal • actionReturnMeasure M π s a := by
  rw [stateReturnMeasure_eq_sum_actionReturnMeasure, pmf_sum_smul_eq_ofReal']

/-- **Distributional Bellman equation, first form (`lemma:DistBellmanEq`, `root.tex:268, 770`)**:
`η^(s, a) = ∑ s', P(s' ∣ s, a) • ∑ a', π(a' ∣ s') • (b_{C(s, a), γ})_# η^(s', a')`. -/
theorem actionReturnMeasure_bellman_eq_double_sum (M : FiniteMDP S A) (π : S → PMF A)
    (s : S) (a : A) :
    actionReturnMeasure M π s a =
      ∑ s' : S, M.trans s a s' • ∑ a' : A, π s' a' •
        affinePushforward (M.cost s a) M.gamma (actionReturnMeasure M π s' a') := by
  rw [← distBellmanOp_eq_sum_affinePushforward M π (fun sa ↦ actionReturnMeasure M π sa.1 sa.2)]
  rw [actionReturnMeasure_eq_distReturnLaw_fn M π, actionReturnMeasure_eq_distReturnLaw_apply M π]
  exact (congrFun (distBellmanOp_distReturnLaw M.trans M.cost M.gamma_nonneg M.gamma_lt_one π)
    (s, a)).symm

/-- **Distributional Bellman equation, second form (`lemma:DistBellmanEq`, `root.tex:269, 771`)**:
`η^(s, a) = ∑ s', P(s' ∣ s, a) • (b_{C(s, a), γ})_# η^{s'}`. -/
theorem actionReturnMeasure_bellman_eq_state (M : FiniteMDP S A) (π : S → PMF A)
    (s : S) (a : A) :
    actionReturnMeasure M π s a =
      ∑ s' : S, M.trans s a s' •
        affinePushforward (M.cost s a) M.gamma (stateReturnMeasure M π s') := by
  rw [actionReturnMeasure_eq_distReturnLaw_apply M π s a]
  rw [← distBellmanOp_distReturnLaw M.trans M.cost M.gamma_nonneg M.gamma_lt_one π]
  rw [distBellmanOp_eq_sum_map_distStateLaw]
  refine Finset.sum_congr rfl fun s' _ ↦ congrArg (M.trans s a s' • ·) ?_
  rw [← actionReturnMeasure_eq_distReturnLaw_fn M π, ← stateReturnMeasure_eq_distStateLaw M π s']
  rw [affinePushforward_def]
  congr 1; funext z
  exact (affineBootstrap_apply (M.cost s a) M.gamma z).symm

/-- `ENNReal.ofReal`-weighted second distributional Bellman equation. -/
theorem actionReturnMeasure_bellman_eq_sum_ofReal (M : FiniteMDP S A) (π : S → PMF A)
    (s : S) (a : A) :
    actionReturnMeasure M π s a =
      ∑ s' : S, ENNReal.ofReal (M.trans s a s').toReal •
        affinePushforward (M.cost s a) M.gamma (stateReturnMeasure M π s') := by
  rw [actionReturnMeasure_bellman_eq_state, pmf_sum_smul_eq_ofReal']

/-- **Uniqueness of the distributional Bellman fixed point**: any finite-first-moment
probability-measure family satisfying `distBellmanOp M.trans M.cost M.gamma π η = η` equals
`actionReturnMeasure M π`. -/
theorem actionReturnMeasure_unique (M : FiniteMDP S A) (π : S → PMF A)
    {η : S × A → Measure ℝ} [∀ sa, IsProbabilityMeasure (η sa)]
    (hmom : ∀ sa, TauCeti.HasFiniteMoment 1 (η sa))
    (hfix : distBellmanOp M.trans M.cost M.gamma π η = η) :
    η = fun sa ↦ actionReturnMeasure M π sa.1 sa.2 := by
  rw [actionReturnMeasure_eq_distReturnLaw_fn M π]
  exact distReturnLaw_unique M.trans M.cost M.gamma_nonneg M.gamma_lt_one π hmom hfix

/-- First-moment Bellman action value identity bridging `actionReturnMeasure` with
`bellmanActionVal` and `randPolicyValue`. -/
theorem integral_actionReturnMeasure_eq (M : FiniteMDP S A) (π : S → PMF A)
    (s : S) (a : A) :
    ∫ z, z ∂actionReturnMeasure M π s a =
      bellmanActionVal M.trans M.cost M.gamma
        (randPolicyValue M.trans M.cost M.gamma_nonneg M.gamma_lt_one π) s a := by
  rw [actionReturnMeasure_def, bellmanActionVal_def]
  have hmap : ∀ s' : S,
      IsFiniteMeasure ((stateReturnMeasure M π s').map fun z ↦ M.cost s a + M.gamma * z) :=
    fun s' ↦ (Measure.isFiniteMeasure_map_iff
      (by fun_prop : Measurable fun z : ℝ ↦ M.cost s a + M.gamma * z).aemeasurable).mpr
      inferInstance
  have hbind : (M.trans s a).toMeasure.bind
      (fun s' ↦ (stateReturnMeasure M π s').map fun z ↦ M.cost s a + M.gamma * z) =
      ∑ s' : S, M.trans s a s' •
        ((stateReturnMeasure M π s').map fun z ↦ M.cost s a + M.gamma * z) := by
    ext E hE
    rw [Measure.bind_apply hE (measurable_of_countable _).aemeasurable, lintegral_fintype]
    simp [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), mul_comm]
  rw [hbind, pmf_sum_smul_eq_ofReal']
  have hint_term : ∀ s' ∈ (Finset.univ : Finset S),
      Integrable (fun z : ℝ ↦ z) (ENNReal.ofReal (M.trans s a s').toReal •
        ((stateReturnMeasure M π s').map fun z ↦ M.cost s a + M.gamma * z)) := by
    intro s' _
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    refine integrable_id_of_ae_mem_Icc (a := M.zMin) (b := M.zMax) ?_
    refine (ae_map_iff
      (by fun_prop : Measurable fun z : ℝ ↦ M.cost s a + M.gamma * z).aemeasurable
      measurableSet_Icc).mpr ?_
    filter_upwards [stateReturnMeasure_ae_mem_Icc M π s'] with z hz
    exact ⟨by calc M.zMin = M.cMin + M.gamma * M.zMin := M.cMin_add_gamma_mul_zMin.symm
        _ ≤ M.cost s a + M.gamma * z :=
          add_le_add (M.cMin_le_cost s a) (mul_le_mul_of_nonneg_left hz.1 M.gamma_nonneg),
      by calc M.cost s a + M.gamma * z ≤ M.cMax + M.gamma * M.zMax :=
          add_le_add (M.cost_le_cMax s a) (mul_le_mul_of_nonneg_left hz.2 M.gamma_nonneg)
        _ = M.zMax := M.cMax_add_gamma_mul_zMax⟩
  rw [integral_finsetSum_measure hint_term]
  have hterm_eq : ∀ s' : S,
      ∫ z, z ∂(ENNReal.ofReal (M.trans s a s').toReal •
        ((stateReturnMeasure M π s').map fun z ↦ M.cost s a + M.gamma * z)) =
      (M.trans s a s').toReal * (M.cost s a + M.gamma *
        randPolicyValue M.trans M.cost M.gamma_nonneg M.gamma_lt_one π s') := fun s' ↦ by
    rw [integral_smul_measure, ENNReal.toReal_ofReal ENNReal.toReal_nonneg, smul_eq_mul,
      integral_map (f := fun x : ℝ ↦ x)
        (by fun_prop : Measurable fun z : ℝ ↦ M.cost s a + M.gamma * z).aemeasurable
        aestronglyMeasurable_id,
      integral_add (integrable_const _) ((integrable_id_stateReturnMeasure M π s').const_mul _),
      integral_const, smul_eq_mul, probReal_univ, one_mul, integral_const_mul,
      integral_stateReturnRV_eq_randPolicyValue]
  simp_rw [hterm_eq, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one,
    one_mul, mul_left_comm, ← Finset.mul_sum]

end BellmanEquations

end DistributionalBellmanBridge

end Papers.arxiv_2405_14749

end
