module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Markovich, Maksim Ryzhov, Marijus
   Vaičiulis, "Inferences for Random Graphs Evolved by Clustering Attachment", arXiv:2403.00551
   (v1), https://arxiv.org/abs/2403.00551. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00551.WeightedSampling
public import TauCeti.Probability.Kernel.IonescuTulcea.Traj
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Combinatorics.SimpleGraph.Measurable
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Submartingale Properties of Node Degrees and Triangle Counts (`arXiv:2403.00551v1`)

Formalization of Section 3.3 and Appendices A.4–A.6 of Markovich, Ryzhov, and Vaičiulis
(`arXiv:2403.00551v1`):

1. **Ionescu–Tulcea CA Trajectory Space, Filtration, and One-Step Conditional Expectation**:
   - `CAGraphState`, `caTotalStepPMF`, Markov transition kernel `caKernel`, Ionescu–Tulcea
     trajectory probability measure `caTrajMeasure`, and natural filtration `caFiltration`
     (`caFiltration_eq_natural`).
   - Almost-sure reachability and domain preservation `ae_caTrajMeasure_domain_and_step` under the
     standing domain hypothesis $(0 < \epsilon \wedge 2 \le n_0) \vee (\epsilon = 0 \wedge 2 \le
     \|\tilde{V}_0\|)$.
   - One-step conditional expectation `condExp_caTrajMeasure_step` and its reduction
     `condExp_caTrajMeasure_step_completeEdgeSet` over `completeEdgeSet` ($\mathcal{E}_t$).
2. **Node Observables, Conditional Expectations, and Submartingales (Propositions 2–3,
   Corollary 3.2)**:
   - `nodeDegreeProcess` ($k_{i, s}$), `nodeTriangleProcess` ($\Delta_{i, s}$), and
     `totalTriangleProcess` ($\Delta_s = \frac{1}{3} \sum_{v \in V_s} \Delta_{v, s}$, Eq.
     `\label{df04}`).
   - Monotonicity a.e. (`nodeDegreeProcess_mono_ae`, `nodeTriangleProcess_mono_ae`), Appendix A.4
     conditional degree increment (`condExp_nodeDegreeProcess_succ`, Eq. `\label{df02}`), Appendix
     A.5 conditional node triangle increment (`condExp_nodeTriangleProcess_succ`), and repaired
     Appendix A.6 conditional total triangle identity (`condExp_totalTriangleProcess_succ`).
   - Submartingale theorems `prop2_nodeDegree_submartingale` (Proposition `\label{Prop2}`),
     `prop3_nodeTriangle_submartingale` (Proposition `\label{Prop3}`), and
     `cor3_2_totalTriangle_submartingale` (Corollary `\label{Cor3.2}`) for all initial and
     appended nodes `i : ℕ`.
3. **Appendix A.6 Erratum Counterexample and Intended-Domain Witness**:
   - `appendixA6_omitted_third_counterexample`: on $G_0 = K_3$ at $s = 0$, the printed Appendix
     A.6 formula without the factor $\frac{1}{3}$ on the newly appended node evaluates a.e. to
     $\frac{8}{3}$ whereas $E[\Delta_1 \mid \mathcal{F}_0] = 2$ a.e.
   - `caSubmartingale_intendedDomain_witness`: explicit joint witness on $K_3$ and $K_{12}$ for
     $(\alpha, \epsilon) \in \{(1, 0), (1, 1)\}$.

## Main declarations

- `Papers.arxiv_2403_00551.CAGraphState`,
  `Papers.arxiv_2403_00551.caTotalStepPMF`,
  `Papers.arxiv_2403_00551.caKernel`,
  `Papers.arxiv_2403_00551.caTrajMeasure`,
  `Papers.arxiv_2403_00551.caFiltration`,
  `Papers.arxiv_2403_00551.caFiltration_eq_natural`,
  `Papers.arxiv_2403_00551.ae_caTrajMeasure_domain_and_step`,
  `Papers.arxiv_2403_00551.condExp_caTrajMeasure_step`,
  `Papers.arxiv_2403_00551.condExp_caTrajMeasure_step_completeEdgeSet`:
  Ionescu–Tulcea Markov chain, natural filtration, reachability, and conditional expectation.
- `Papers.arxiv_2403_00551.nodeDegreeProcess`,
  `Papers.arxiv_2403_00551.nodeTriangleProcess`,
  `Papers.arxiv_2403_00551.totalTriangleProcess`,
  `Papers.arxiv_2403_00551.condExp_nodeDegreeProcess_succ`,
  `Papers.arxiv_2403_00551.condExp_nodeTriangleProcess_succ`,
  `Papers.arxiv_2403_00551.condExp_totalTriangleProcess_succ`,
  `Papers.arxiv_2403_00551.prop2_nodeDegree_submartingale`,
  `Papers.arxiv_2403_00551.prop3_nodeTriangle_submartingale`,
  `Papers.arxiv_2403_00551.cor3_2_totalTriangle_submartingale`:
  processes, conditional expectations, and submartingale theorems.
- `Papers.arxiv_2403_00551.appendixA6_omitted_third_counterexample`,
  `Papers.arxiv_2403_00551.caSubmartingale_intendedDomain_witness`:
  verified Appendix A.6 counterexample and joint intended-domain non-vacuity witness.

## Source correspondence

- `subsec3.3ANOR.tex` (`arXiv:2403.00551v1`):
  - Filtration $\mathcal{F}_t = \sigma\{G_0, \dots, G_t\}$, Proposition `\label{Prop2}`,
    Proposition `\label{Prop3}`, total triangles Eq. `\label{df04}`, and Corollary `\label{Cor3.2}`.
- `appendix.tex` (`arXiv:2403.00551v1`, lines 230–345):
  - Appendices A.4–A.6 proofs and Eq. `\label{df02}`.

## Formalization Notes

- Appendix A.6 (`appendix.tex`, line 332, `arXiv:2403.00551v1`):
  in the decomposition of $E(\Delta_{t+1} \mid \mathcal{F}_t)$ from Eq. `\label{df04}`, the
  factor $\frac{1}{3}$ is omitted in front of the newly appended node term
  $E(\Delta_{\|V_0\|+t+1, t+1} \mid \mathcal{F}_t)$ (formalized in
  `appendixA6_omitted_third_counterexample` on $G_0 = K_3$, where the printed RHS equals
  $\frac{8}{3}$ while $E(\Delta_1 \mid \mathcal{F}_0) = 2$ a.e.; repaired in
  `condExp_totalTriangleProcess_succ`).
-/

@[expose] public section

open Filter Finset MeasurableSpace MeasureTheory Preorder ProbabilityTheory SimpleGraph
open scoped ENNReal MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2403_00551

attribute [local instance 10] Classical.propDecidable

section TrajSpaceAndFiltration

/-- Step-`t` state type of the clustering attachment Markov chain: simple graphs on
`Fin (n₀ + t)` vertices. -/
abbrev CAGraphState (n₀ t : ℕ) : Type := SimpleGraph (Fin (n₀ + t))

/-- Totalized one-step CA transition PMF from `G : SimpleGraph (Fin n)` to
`SimpleGraph (Fin (n + 1))`: equals `caStepPMF G α ε hε hdom` whenever the standing domain
condition `(0 < ε ∧ 2 ≤ Fintype.card (Fin n)) ∨ (ε = 0 ∧ 2 ≤ (activeClusteringVertices G).card)`
holds, and falls back to `PMF.pure (appendNode G ∅)` otherwise. -/
noncomputable def caTotalStepPMF {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (α ε : ℝ) (hε : 0 ≤ ε) : PMF (SimpleGraph (Fin (n + 1))) :=
  by
    classical
    exact if hdom : (0 < ε ∧ 2 ≤ Fintype.card (Fin n)) ∨
        (ε = 0 ∧ 2 ≤ (activeClusteringVertices G).card)
      then caStepPMF G α ε hε hdom
      else PMF.pure (appendNode G ∅)

/-- Definitional unfolding of `caTotalStepPMF`. -/
theorem caTotalStepPMF_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (α ε : ℝ) (hε : 0 ≤ ε) :
    caTotalStepPMF G α ε hε =
      by
        classical
        exact if hdom : (0 < ε ∧ 2 ≤ Fintype.card (Fin n)) ∨
            (ε = 0 ∧ 2 ≤ (activeClusteringVertices G).card)
          then caStepPMF G α ε hε hdom
          else PMF.pure (appendNode G ∅) :=
  rfl

/-- Evaluation of `caTotalStepPMF` when the standing domain condition holds. -/
theorem caTotalStepPMF_of_domain {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (α ε : ℝ) (hε : 0 ≤ ε)
    (hdom : (0 < ε ∧ 2 ≤ Fintype.card (Fin n)) ∨
      (ε = 0 ∧ 2 ≤ (activeClusteringVertices G).card)) :
    caTotalStepPMF G α ε hε = caStepPMF G α ε hε hdom := by
  classical
  rw [caTotalStepPMF_def, dite_eq_left hdom]

/-- Evaluation of `caTotalStepPMF` outside the standing domain condition. -/
theorem caTotalStepPMF_of_not_domain {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (α ε : ℝ) (hε : 0 ≤ ε)
    (hndom : ¬ ((0 < ε ∧ 2 ≤ Fintype.card (Fin n)) ∨
      (ε = 0 ∧ 2 ≤ (activeClusteringVertices G).card))) :
    caTotalStepPMF G α ε hε = PMF.pure (appendNode G ∅) := by
  classical
  rw [caTotalStepPMF_def, dite_eq_right hndom]

/-- One-step Markov transition kernel `caKernel n₀ α ε hε t` mapping a trajectory prefix
up to step `t` (`(s : Finset.Iic t) → CAGraphState n₀ s`) to `caTotalStepPMF`. -/
noncomputable def caKernel (n₀ : ℕ) (α ε : ℝ) (hε : 0 ≤ ε) (t : ℕ) :
    Kernel ((s : Finset.Iic t) → CAGraphState n₀ s) (CAGraphState n₀ (t + 1)) :=
  ProbabilityTheory.Kernel.ofPMF fun hist ↦
    caTotalStepPMF (hist ⟨t, Finset.mem_Iic.mpr le_rfl⟩) α ε hε

/-- Definitional unfolding of `caKernel`. -/
theorem caKernel_def (n₀ : ℕ) (α ε : ℝ) (hε : 0 ≤ ε) (t : ℕ) :
    caKernel n₀ α ε hε t =
      ProbabilityTheory.Kernel.ofPMF fun hist ↦
        caTotalStepPMF (hist ⟨t, Finset.mem_Iic.mpr le_rfl⟩) α ε hε :=
  rfl

noncomputable instance instIsMarkovKernelCaKernel (n₀ : ℕ) (α ε : ℝ) (hε : 0 ≤ ε) (t : ℕ) :
    IsMarkovKernel (caKernel n₀ α ε hε t) := by
  rw [caKernel_def]
  infer_instance

/-- Pointwise measure evaluation of `caKernel`. -/
@[simp]
theorem caKernel_apply (n₀ : ℕ) (α ε : ℝ) (hε : 0 ≤ ε) (t : ℕ)
    (hist : (s : Finset.Iic t) → CAGraphState n₀ s) :
    caKernel n₀ α ε hε t hist =
      (caTotalStepPMF (hist ⟨t, Finset.mem_Iic.mpr le_rfl⟩) α ε hε).toMeasure :=
  ProbabilityTheory.Kernel.ofPMF_apply _ hist

/-- Ionescu–Tulcea trajectory probability measure on `(t : ℕ) → CAGraphState n₀ t` starting
from initial graph `G₀ : CAGraphState n₀ 0`. -/
noncomputable def caTrajMeasure {n₀ : ℕ} (G₀ : CAGraphState n₀ 0) (α ε : ℝ) (hε : 0 ≤ ε) :
    Measure ((t : ℕ) → CAGraphState n₀ t) :=
  ProbabilityTheory.Kernel.trajMeasure (Measure.dirac G₀) (caKernel n₀ α ε hε)

/-- Definitional unfolding of `caTrajMeasure`. -/
theorem caTrajMeasure_def {n₀ : ℕ} (G₀ : CAGraphState n₀ 0) (α ε : ℝ) (hε : 0 ≤ ε) :
    caTrajMeasure G₀ α ε hε =
      ProbabilityTheory.Kernel.trajMeasure (Measure.dirac G₀) (caKernel n₀ α ε hε) :=
  rfl

noncomputable instance instIsProbabilityMeasureCaTrajMeasure {n₀ : ℕ}
    (G₀ : CAGraphState n₀ 0) (α ε : ℝ) (hε : 0 ≤ ε) :
    IsProbabilityMeasure (caTrajMeasure G₀ α ε hε) := by
  rw [caTrajMeasure_def]
  infer_instance

/-- Natural filtration $\mathcal{F}_t = \sigma\{G_0, G_1, \dots, G_t\}$ on the CA trajectory
space `(t : ℕ) → CAGraphState n₀ t`. -/
def caFiltration (n₀ : ℕ) :
    Filtration ℕ (MeasurableSpace.pi (X := CAGraphState n₀)) :=
  MeasureTheory.Filtration.piLE

/-- Definitional unfolding of `caFiltration`. -/
theorem caFiltration_def (n₀ : ℕ) :
    caFiltration n₀ = MeasureTheory.Filtration.piLE :=
  rfl

/-- `caFiltration n₀` coincides with Mathlib's `Filtration.natural` generated by the
coordinate process `fun t ω ↦ ω t`. -/
theorem caFiltration_eq_natural (n₀ : ℕ)
    [∀ t, TopologicalSpace (CAGraphState n₀ t)]
    [∀ t, TopologicalSpace.MetrizableSpace (CAGraphState n₀ t)]
    [∀ t, BorelSpace (CAGraphState n₀ t)] :
    caFiltration n₀ =
      MeasureTheory.Filtration.natural (fun t ω ↦ ω t)
        (fun t ↦ (measurable_pi_apply t).stronglyMeasurable) := by
  ext t s
  rw [caFiltration_def, Filtration.natural_eq_comap]
  rfl

/-- `CAGraphState n₀ t` admits compatible Polish/Borel discrete topologies witnessing
`caFiltration_eq_natural` unconditionally. -/
theorem caFiltration_eq_natural_discrete (n₀ : ℕ) :
    ∃ (τ : ∀ t, TopologicalSpace (CAGraphState n₀ t))
      (hmet : ∀ t, @TopologicalSpace.MetrizableSpace (CAGraphState n₀ t) (τ t))
      (hbor : ∀ t, @BorelSpace (CAGraphState n₀ t) (τ t) SimpleGraph.instMeasurableSpace)
      (hsm : ∀ t, @StronglyMeasurable ((s : ℕ) → CAGraphState n₀ s) (CAGraphState n₀ t)
        (τ t) (MeasurableSpace.pi (X := CAGraphState n₀)) (fun ω ↦ ω t)),
      caFiltration n₀ =
        @MeasureTheory.Filtration.natural ((t : ℕ) → CAGraphState n₀ t) ℕ
          (MeasurableSpace.pi (X := CAGraphState n₀)) (CAGraphState n₀)
          τ hmet (fun _ ↦ SimpleGraph.instMeasurableSpace) hbor inferInstance
          (fun t ω ↦ ω t) hsm := by
  have hex : ∀ t, ∃ (τ : TopologicalSpace (CAGraphState n₀ t)),
      @TopologicalSpace.MetrizableSpace (CAGraphState n₀ t) τ ∧
      @BorelSpace (CAGraphState n₀ t) τ SimpleGraph.instMeasurableSpace := by
    intro t
    let _ : TopologicalSpace (CAGraphState n₀ t) := ⊥
    have hdisc : DiscreteTopology (CAGraphState n₀ t) := ⟨rfl⟩
    have hpol : PolishSpace (CAGraphState n₀ t) := inferInstance
    exact ⟨⊥, inferInstance, DiscreteMeasurableSpace.toBorelSpace⟩
  choose τ hmet hbor using hex
  have hsm : ∀ t, @StronglyMeasurable ((s : ℕ) → CAGraphState n₀ s) (CAGraphState n₀ t)
      (τ t) (MeasurableSpace.pi (X := CAGraphState n₀)) (fun ω ↦ ω t) := by
    intro t
    let _ := τ t
    have := hmet t
    have := hbor t
    exact (measurable_pi_apply t).stronglyMeasurable
  exact ⟨τ, hmet, hbor, hsm, @caFiltration_eq_natural n₀ τ hmet hbor⟩

private lemma stronglyMeasurable_comp_frestrictLe {n₀ t : ℕ}
    (f : ((s : Finset.Iic t) → CAGraphState n₀ s) → ℝ) :
    StronglyMeasurable[caFiltration n₀ t] (fun ω ↦ f (frestrictLe t ω)) := by
  rw [caFiltration_def, Filtration.piLE_eq_comap_frestrictLe]
  exact Measurable.of_discrete.stronglyMeasurable.comp_measurable
    (comap_measurable (frestrictLe t))

end TrajSpaceAndFiltration

section ReachabilityAndCondExp

/-- Under `caTrajMeasure G₀ α ε hε`, the coordinate at time `0` equals `G₀` almost surely. -/
theorem ae_caTrajMeasure_zero {n₀ : ℕ} (G₀ : CAGraphState n₀ 0) (α ε : ℝ) (hε : 0 ≤ ε) :
    ∀ᵐ ω ∂caTrajMeasure G₀ α ε hε, ω 0 = G₀ := by
  let e₀ : ((s : Finset.Iic 0) → CAGraphState n₀ s) ≃ᵐ CAGraphState n₀ 0 :=
    MeasurableEquiv.piUnique (fun s : Finset.Iic 0 ↦ CAGraphState n₀ s)
  have hmap0 : (caTrajMeasure G₀ α ε hε).map (frestrictLe 0) =
      Measure.dirac (e₀.symm G₀) := by
    rw [caTrajMeasure_def, ProbabilityTheory.Kernel.trajMeasure,
      Measure.map_comp _ _ (measurable_frestrictLe 0),
      ProbabilityTheory.Kernel.traj_map_frestrictLe,
      ProbabilityTheory.Kernel.partialTraj_self, Measure.id_comp,
      Measure.map_dirac G₀]
  have hae : ∀ᵐ hist ∂(caTrajMeasure G₀ α ε hε).map (frestrictLe 0), hist = e₀.symm G₀ := by
    rw [hmap0, ae_dirac_iff (measurableSet_singleton _)]
  filter_upwards [ae_of_ae_map (measurable_frestrictLe 0).aemeasurable hae] with ω hω
  have h0 : frestrictLe 0 ω ⟨0, Finset.mem_Iic.mpr le_rfl⟩ =
      e₀.symm G₀ ⟨0, Finset.mem_Iic.mpr le_rfl⟩ := congrFun hω _
  rw [MeasurableEquiv.piUnique_symm_apply] at h0
  exact h0

private def stepReachableSet (n₀ : ℕ) (α ε : ℝ) (hε : 0 ≤ ε) (t : ℕ) :
    Set (((s : Finset.Iic t) → CAGraphState n₀ s) × CAGraphState n₀ (t + 1)) :=
  {p | ∃ hdom : (0 < ε ∧ 2 ≤ Fintype.card (Fin (n₀ + t))) ∨
      (ε = 0 ∧ 2 ≤ (activeClusteringVertices (p.1 ⟨t, Finset.mem_Iic.mpr le_rfl⟩)).card),
    ∃ W ∈ (caPairPMF (p.1 ⟨t, Finset.mem_Iic.mpr le_rfl⟩) α ε hε hdom).support,
      p.2 = appendNode (p.1 ⟨t, Finset.mem_Iic.mpr le_rfl⟩) W}

private lemma ae_stepReachableSet {n₀ : ℕ} (G₀ : CAGraphState n₀ 0) (α ε : ℝ) (hε : 0 ≤ ε)
    (t : ℕ)
    (hdom_t : ∀ᵐ (ω : (s : ℕ) → CAGraphState n₀ s) ∂caTrajMeasure G₀ α ε hε,
      (0 < ε ∧ 2 ≤ Fintype.card (Fin (n₀ + t))) ∨
        (ε = 0 ∧ 2 ≤ (activeClusteringVertices (ω t)).card)) :
    ∀ᵐ (ω : (s : ℕ) → CAGraphState n₀ s) ∂caTrajMeasure G₀ α ε hε,
      ∃ hdom : (0 < ε ∧ 2 ≤ Fintype.card (Fin (n₀ + t))) ∨
        (ε = 0 ∧ 2 ≤ (activeClusteringVertices (ω t)).card),
        ∃ W ∈ (caPairPMF (ω t) α ε hε hdom).support, ω (t + 1) = appendNode (ω t) W := by
  let μ := caTrajMeasure G₀ α ε hε
  let S := stepReachableSet n₀ α ε hε t
  have hmeas_S : MeasurableSet S := MeasurableSet.of_discrete
  let φ : ((s : ℕ) → CAGraphState n₀ s) →
      ((s : Finset.Iic t) → CAGraphState n₀ s) × CAGraphState n₀ (t + 1) :=
    fun ω ↦ (frestrictLe t ω, ω (t + 1))
  have hφ : Measurable φ := by fun_prop
  have hae_pref : ∀ᵐ hist ∂μ.map (frestrictLe t),
      (0 < ε ∧ 2 ≤ Fintype.card (Fin (n₀ + t))) ∨
        (ε = 0 ∧ 2 ≤
          (activeClusteringVertices (hist ⟨t, Finset.mem_Iic.mpr le_rfl⟩)).card) :=
    (ae_map_iff (measurable_frestrictLe t).aemeasurable MeasurableSet.of_discrete).mpr hdom_t
  have hnull : (μ.map φ) Sᶜ = 0 := by
    dsimp only [μ]
    rw [caTrajMeasure_def,
      ← ProbabilityTheory.Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
      Measure.compProd_apply hmeas_S.compl]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hae_pref] with hist hdom
    rw [caKernel_apply,
      caTotalStepPMF_of_domain (hist ⟨t, Finset.mem_Iic.mpr le_rfl⟩) α ε hε hdom,
      caStepPMF_def]
    refine (PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete).mpr ?_
    rw [PMF.support_map, Set.disjoint_left]
    rintro _ ⟨W, hW, rfl⟩ hnot
    exact hnot ⟨hdom, W, hW, rfl⟩
  have hmem : ∀ᵐ ω ∂μ, φ ω ∈ S := by
    refine ae_of_ae_map hφ.aemeasurable ?_
    rw [ae_iff]
    exact hnull
  filter_upwards [hmem] with ω hω
  change ∃ hdom : (0 < ε ∧ 2 ≤ Fintype.card (Fin (n₀ + t))) ∨
      (ε = 0 ∧ 2 ≤ (activeClusteringVertices ((φ ω).1 ⟨t, Finset.mem_Iic.mpr le_rfl⟩)).card),
    ∃ W ∈ (caPairPMF ((φ ω).1 ⟨t, Finset.mem_Iic.mpr le_rfl⟩) α ε hε hdom).support,
      (φ ω).2 = appendNode ((φ ω).1 ⟨t, Finset.mem_Iic.mpr le_rfl⟩) W
  exact hω

private lemma activeClusteringVertices_congr_decidable {V : Type*} [Fintype V]
    (G : SimpleGraph V) (inst₁ inst₂ : DecidableRel G.Adj) :
    @activeClusteringVertices V _ G inst₁ = @activeClusteringVertices V _ G inst₂ := by
  cases Subsingleton.elim inst₁ inst₂
  rfl

/-- Almost-sure reachability and domain preservation along `caTrajMeasure G₀ α ε hε`: when `G₀`
satisfies the standing domain condition, `μ`-a.e. trajectory `ω` satisfies the domain condition at
every step `t` and advances via `ω (t + 1) = appendNode (ω t) W` for some
`W ∈ (caPairPMF (ω t) α ε hε hdom).support`. -/
theorem ae_caTrajMeasure_domain_and_step {n₀ : ℕ} (G₀ : CAGraphState n₀ 0)
    [DecidableRel G₀.Adj] {α ε : ℝ} (hε : 0 ≤ ε)
    (hdom₀ : (0 < ε ∧ 2 ≤ n₀) ∨ (ε = 0 ∧ 2 ≤ (activeClusteringVertices G₀).card)) :
    ∀ᵐ (ω : (s : ℕ) → CAGraphState n₀ s) ∂caTrajMeasure G₀ α ε hε, ∀ t : ℕ,
      ∃ hdom : (0 < ε ∧ 2 ≤ Fintype.card (Fin (n₀ + t))) ∨
        (ε = 0 ∧ 2 ≤ (activeClusteringVertices (ω t)).card),
        ∃ W ∈ (caPairPMF (ω t) α ε hε hdom).support, ω (t + 1) = appendNode (ω t) W := by
  have hdom_step : ∀ t : ℕ, ∀ᵐ (ω : (s : ℕ) → CAGraphState n₀ s) ∂caTrajMeasure G₀ α ε hε,
      (0 < ε ∧ 2 ≤ Fintype.card (Fin (n₀ + t))) ∨
        (ε = 0 ∧ 2 ≤ (activeClusteringVertices (ω t)).card) := by
    intro t
    induction t with
    | zero =>
      filter_upwards [ae_caTrajMeasure_zero G₀ α ε hε] with ω hω
      rw [hω, Fintype.card_fin]
      rcases hdom₀ with ⟨hεpos, hcard⟩ | ⟨rfl, hcard⟩
      · exact Or.inl ⟨hεpos, hcard⟩
      · refine Or.inr ⟨rfl, ?_⟩
        rw [activeClusteringVertices_congr_decidable G₀ _ _]
        exact hcard
    | succ t ih =>
      filter_upwards [ae_stepReachableSet G₀ α ε hε t ih] with ω ⟨hdom, W, _, hω⟩
      rw [hω]
      convert appendNode_domain_preserved (ω t) hdom W
  rw [ae_all_iff]
  intro t
  exact ae_stepReachableSet G₀ α ε hε t (hdom_step t)

/-- One-step conditional expectation formula for `caTrajMeasure` given `caFiltration n₀ t`,
proved via `ProbabilityTheory.Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure` and
`Measure.setIntegral_compProd`. -/
theorem condExp_caTrajMeasure_step {n₀ : ℕ} (G₀ : CAGraphState n₀ 0) (α ε : ℝ) (hε : 0 ≤ ε)
    (t : ℕ)
    (f : ((s : Finset.Iic t) → CAGraphState n₀ s) → CAGraphState n₀ (t + 1) → ℝ) :
    (caTrajMeasure G₀ α ε hε)[(fun ω ↦ f (frestrictLe t ω) (ω (t + 1))) |
      caFiltration n₀ t] =ᵐ[caTrajMeasure G₀ α ε hε]
      fun ω ↦ ∑ g : CAGraphState n₀ (t + 1),
        (caTotalStepPMF (ω t) α ε hε g).toReal * f (frestrictLe t ω) g := by
  let μ := caTrajMeasure G₀ α ε hε
  let g₀ : ((s : Finset.Iic t) → CAGraphState n₀ s) → ℝ :=
    fun hist ↦ ∑ g : CAGraphState n₀ (t + 1),
      (caTotalStepPMF (hist ⟨t, Finset.mem_Iic.mpr le_rfl⟩) α ε hε g).toReal * f hist g
  let φ : ((s : ℕ) → CAGraphState n₀ s) →
      ((s : Finset.Iic t) → CAGraphState n₀ s) × CAGraphState n₀ (t + 1) :=
    fun ω ↦ (frestrictLe t ω, ω (t + 1))
  have hφ : Measurable φ := by fun_prop
  have hH_sm : StronglyMeasurable (Function.uncurry f) :=
    Measurable.of_discrete.stronglyMeasurable
  have hF_sm : StronglyMeasurable (fun ω ↦ f (frestrictLe t ω) (ω (t + 1))) :=
    hH_sm.comp_measurable hφ
  obtain ⟨C, hC⟩ := Finite.exists_le (fun p ↦ ‖Function.uncurry f p‖)
  have hF_int : Integrable (fun ω ↦ f (frestrictLe t ω) (ω (t + 1))) μ :=
    Integrable.of_bound hF_sm.aestronglyMeasurable C (ae_of_all μ fun ω ↦ hC (φ ω))
  have hg₀_sm : StronglyMeasurable g₀ := Measurable.of_discrete.stronglyMeasurable
  have hG_sm : StronglyMeasurable[caFiltration n₀ t] (fun ω ↦ g₀ (frestrictLe t ω)) :=
    stronglyMeasurable_comp_frestrictLe g₀
  obtain ⟨C', hC'⟩ := Finite.exists_le (fun hist ↦ ‖g₀ hist‖)
  have hG_int : Integrable (fun ω ↦ g₀ (frestrictLe t ω)) μ :=
    Integrable.of_bound (hG_sm.mono (caFiltration n₀ |>.le t)).aestronglyMeasurable
      C' (ae_of_all μ fun ω ↦ hC' (frestrictLe t ω))
  refine (ae_eq_condExp_of_forall_setIntegral_eq (caFiltration n₀ |>.le t) hF_int
    (fun s _ _ ↦ hG_int.integrableOn) ?_ hG_sm.aestronglyMeasurable).symm
  intro s hs _
  rw [caFiltration_def, Filtration.piLE_eq_comap_frestrictLe] at hs
  rcases hs with ⟨A, hA, rfl⟩
  have hpre : frestrictLe t ⁻¹' A = φ ⁻¹' (A ×ˢ Set.univ) := by
    ext ω
    simp [φ]
  have hcomp : μ.map φ =
      (Measure.map (frestrictLe t)
        (ProbabilityTheory.Kernel.trajMeasure (Measure.dirac G₀) (caKernel n₀ α ε hε))) ⊗ₘ
        caKernel n₀ α ε hε t := by
    dsimp only [μ]
    rw [caTrajMeasure_def,
      ← ProbabilityTheory.Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure]
  have hF_int_on : IntegrableOn (Function.uncurry f) (A ×ˢ Set.univ)
      ((Measure.map (frestrictLe t)
        (ProbabilityTheory.Kernel.trajMeasure (Measure.dirac G₀) (caKernel n₀ α ε hε))) ⊗ₘ
        caKernel n₀ α ε hε t) := by
    rw [← hcomp]
    refine IntegrableOn.mono_set ?_ (Set.subset_univ _)
    exact Integrable.integrableOn
      (Integrable.of_bound hH_sm.aestronglyMeasurable C (ae_of_all _ hC))
  have hFu : (fun ω ↦ f (frestrictLe t ω) (ω (t + 1))) =
      fun ω ↦ Function.uncurry f (φ ω) := rfl
  rw [← MeasureTheory.setIntegral_map hA hg₀_sm.aestronglyMeasurable
      (measurable_frestrictLe t).aemeasurable,
    hpre, hFu,
    ← MeasureTheory.setIntegral_map (hA.prod MeasurableSet.univ) hH_sm.aestronglyMeasurable
      hφ.aemeasurable,
    hcomp, Measure.setIntegral_compProd hA MeasurableSet.univ hF_int_on]
  refine setIntegral_congr_fun hA fun hist _ ↦ ?_
  rw [Measure.restrict_univ, caKernel_apply, PMF.integral_eq_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [smul_eq_mul, Function.uncurry_apply_pair]

/-- Canonical unordered-pair map `Sym2 V → Finset V` sending `s(i, j)` to `{i, j}`. -/
def sym2ToPair {V : Type*} [DecidableEq V] : Sym2 V → Finset V :=
  Sym2.lift ⟨fun i j ↦ ({i, j} : Finset V), fun i j ↦ Finset.pair_comm i j⟩

/-- Definitional unfolding of `sym2ToPair`. -/
theorem sym2ToPair_def {V : Type*} [DecidableEq V] :
    (sym2ToPair : Sym2 V → Finset V) =
      Sym2.lift ⟨fun i j ↦ ({i, j} : Finset V), fun i j ↦ Finset.pair_comm i j⟩ :=
  rfl

/-- Evaluation of `sym2ToPair` on `s(i, j)`. -/
@[simp]
theorem sym2ToPair_mk {V : Type*} [DecidableEq V] (i j : V) :
    sym2ToPair s(i, j) = ({i, j} : Finset V) :=
  rfl

/-- Reduction of the step expectation over `caStepPMF G α ε hε hdom` to a sum over
`completeEdgeSet (Fin n)` weighted by `wswrSym2Prob (caProb G α ε) e`. -/
theorem sum_caStepPMF_eq_sum_completeEdgeSet {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (α ε : ℝ) (hε : 0 ≤ ε)
    (hdom : (0 < ε ∧ 2 ≤ Fintype.card (Fin n)) ∨
      (ε = 0 ∧ 2 ≤ (activeClusteringVertices G).card))
    (ψ : SimpleGraph (Fin (n + 1)) → ℝ) :
    (∑ g : SimpleGraph (Fin (n + 1)), (caStepPMF G α ε hε hdom g).toReal * ψ g) =
      ∑ e ∈ completeEdgeSet (Fin n),
        wswrSym2Prob (caProb G α ε) e * ψ (appendNode G (sym2ToPair e)) := by
  classical
  have hmap : (∑ g : SimpleGraph (Fin (n + 1)), (caStepPMF G α ε hε hdom g).toReal * ψ g) =
      ∑ W : Finset (Fin n), (caPairPMF G α ε hε hdom W).toReal * ψ (appendNode G W) := by
    have h1 : (∑ g : SimpleGraph (Fin (n + 1)), (caStepPMF G α ε hε hdom g).toReal * ψ g) =
        ∫ g, ψ g ∂(caStepPMF G α ε hε hdom).toMeasure := by
      rw [PMF.integral_eq_sum]
      simp [smul_eq_mul]
    have h2 : ∫ g, ψ g ∂(caStepPMF G α ε hε hdom).toMeasure =
        ∫ W, ψ (appendNode G W) ∂(caPairPMF G α ε hε hdom).toMeasure := by
      rw [caStepPMF_def, ← PMF.toMeasure_map _ _ Measurable.of_discrete,
        integral_map Measurable.of_discrete.aemeasurable
          Measurable.of_discrete.aestronglyMeasurable]
    have h3 : ∫ W, ψ (appendNode G W) ∂(caPairPMF G α ε hε hdom).toMeasure =
        ∑ W : Finset (Fin n), (caPairPMF G α ε hε hdom W).toReal * ψ (appendNode G W) := by
      rw [PMF.integral_eq_sum]
      simp [smul_eq_mul]
    exact h1.trans (h2.trans h3)
  rw [hmap]
  have hsub : (∑ W : Finset (Fin n), (caPairPMF G α ε hε hdom W).toReal * ψ (appendNode G W)) =
      ∑ W ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin n)),
        (caPairPMF G α ε hε hdom W).toReal * ψ (appendNode G W) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun W _ hW ↦ ?_).symm
    have hsupp : W ∉ (caPairPMF G α ε hε hdom).support := by
      intro hs
      exact hW (Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ W, card_eq_two_of_mem_support_caPairPMF G α ε hε hdom hs⟩)
    rw [PMF.mem_support_iff, not_not] at hsupp
    simp [hsupp]
  rw [hsub]
  refine (Finset.sum_bij (fun e _ ↦ sym2ToPair e) ?_ ?_ ?_ ?_).symm
  · intro e he
    induction e using Sym2.ind with
    | _ i j =>
      rw [mem_completeEdgeSet_mk] at he
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair he⟩
  · intro e₁ he₁ e₂ he₂ heq
    induction e₁ using Sym2.ind with
    | _ i₁ j₁ =>
      induction e₂ using Sym2.ind with
      | _ i₂ j₂ =>
        rw [mem_completeEdgeSet_mk] at he₁ he₂
        simp only [sym2ToPair_mk] at heq
        have hi₁ : i₁ ∈ ({i₂, j₂} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self i₁ {j₁}
        have hj₁ : j₁ ∈ ({i₂, j₂} : Finset (Fin n)) :=
          heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j₁)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi₁ hj₁
        rcases hi₁ with rfl | rfl <;> rcases hj₁ with rfl | rfl
        · exact False.elim (he₁ rfl)
        · rfl
        · exact Sym2.eq_swap
        · exact False.elim (he₁ rfl)
  · intro W hW
    obtain ⟨_, hcard⟩ := Finset.mem_powersetCard.mp hW
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hcard
    exact ⟨s(i, j), mem_completeEdgeSet_mk.mpr hij, rfl⟩
  · intro e he
    induction e using Sym2.ind with
    | _ i j =>
      rw [mem_completeEdgeSet_mk] at he
      rw [sym2ToPair_mk, caPairPMF_apply G α ε hε hdom he, wswrSym2Prob_mk_of_ne _ he,
        ENNReal.toReal_ofReal (wswrPairProb_nonneg (caProb_nonneg G hε)
          (caProb_lt_one G α hε hdom) i j)]

/-- Specialization of `condExp_caTrajMeasure_step` to a state function
`ψ : CAGraphState n₀ (t + 1) → ℝ` on reachable histories, reducing the expectation over
`completeEdgeSet (Fin (n₀ + t))` with weights `wswrSym2Prob (caProb (ω t) α ε) e`. -/
theorem condExp_caTrajMeasure_step_completeEdgeSet {n₀ : ℕ} (G₀ : CAGraphState n₀ 0)
    [DecidableRel G₀.Adj] {α ε : ℝ} (hε : 0 ≤ ε)
    (hdom₀ : (0 < ε ∧ 2 ≤ n₀) ∨ (ε = 0 ∧ 2 ≤ (activeClusteringVertices G₀).card))
    (t : ℕ) (ψ : CAGraphState n₀ (t + 1) → ℝ) :
    (caTrajMeasure G₀ α ε hε)[(fun ω ↦ ψ (ω (t + 1))) | caFiltration n₀ t]
      =ᵐ[caTrajMeasure G₀ α ε hε]
      fun ω ↦ ∑ e ∈ completeEdgeSet (Fin (n₀ + t)),
        wswrSym2Prob (caProb (ω t) α ε) e * ψ (appendNode (ω t) (sym2ToPair e)) := by
  filter_upwards [condExp_caTrajMeasure_step G₀ α ε hε t (fun _ g ↦ ψ g),
    ae_caTrajMeasure_domain_and_step G₀ hε hdom₀] with ω hce hreach
  obtain ⟨hdom, _, _, _⟩ := hreach t
  rw [hce, caTotalStepPMF_of_domain (ω t) α ε hε hdom]
  exact sum_caStepPMF_eq_sum_completeEdgeSet (ω t) α ε hε hdom ψ

end ReachabilityAndCondExp

section NodeObservablesAndSubmartingales

/-- Node degree process $k_{i, s}$ along a CA trajectory $\omega$: equal to `0` before node `i`
is present (`¬ i < n₀ + s`), and `((ω s).degree ⟨i, h⟩ : ℝ)` when `i < n₀ + s`. -/
noncomputable def nodeDegreeProcess (n₀ i : ℕ) (ω : (t : ℕ) → CAGraphState n₀ t)
    (s : ℕ) : ℝ :=
  if h : i < n₀ + s then ((ω s).degree ⟨i, h⟩ : ℝ) else 0

/-- Definitional unfolding of `nodeDegreeProcess`. -/
theorem nodeDegreeProcess_def (n₀ i : ℕ) (ω : (t : ℕ) → CAGraphState n₀ t) (s : ℕ) :
    nodeDegreeProcess n₀ i ω s =
      if h : i < n₀ + s then ((ω s).degree ⟨i, h⟩ : ℝ) else 0 :=
  rfl

/-- Evaluation of `nodeDegreeProcess` once vertex `i` is present (`i < n₀ + s`). -/
theorem nodeDegreeProcess_of_lt {n₀ i s : ℕ} (h : i < n₀ + s)
    (ω : (t : ℕ) → CAGraphState n₀ t) :
    nodeDegreeProcess n₀ i ω s = ((ω s).degree ⟨i, h⟩ : ℝ) :=
  dite_eq_left h

/-- Evaluation of `nodeDegreeProcess` before vertex `i` is present (`n₀ + s ≤ i`). -/
theorem nodeDegreeProcess_of_le {n₀ i s : ℕ} (h : n₀ + s ≤ i)
    (ω : (t : ℕ) → CAGraphState n₀ t) :
    nodeDegreeProcess n₀ i ω s = 0 :=
  dite_eq_right (not_lt.mpr h)

/-- Nonnegativity of `nodeDegreeProcess`. -/
theorem nodeDegreeProcess_nonneg (n₀ i : ℕ) (ω : (t : ℕ) → CAGraphState n₀ t) (s : ℕ) :
    0 ≤ nodeDegreeProcess n₀ i ω s := by
  rw [nodeDegreeProcess_def]
  split_ifs <;> positivity

/-- Node triangle-count process $\Delta_{i, s}$ along a CA trajectory $\omega$: equal to `0`
before node `i` is present (`¬ i < n₀ + s`), and `(nodeTriangleCount (ω s) ⟨i, h⟩ : ℝ)` when
`i < n₀ + s`. -/
noncomputable def nodeTriangleProcess (n₀ i : ℕ) (ω : (t : ℕ) → CAGraphState n₀ t)
    (s : ℕ) : ℝ :=
  if h : i < n₀ + s then (nodeTriangleCount (ω s) ⟨i, h⟩ : ℝ) else 0

/-- Definitional unfolding of `nodeTriangleProcess`. -/
theorem nodeTriangleProcess_def (n₀ i : ℕ) (ω : (t : ℕ) → CAGraphState n₀ t) (s : ℕ) :
    nodeTriangleProcess n₀ i ω s =
      if h : i < n₀ + s then (nodeTriangleCount (ω s) ⟨i, h⟩ : ℝ) else 0 :=
  rfl

/-- Evaluation of `nodeTriangleProcess` once vertex `i` is present (`i < n₀ + s`). -/
theorem nodeTriangleProcess_of_lt {n₀ i s : ℕ} (h : i < n₀ + s)
    (ω : (t : ℕ) → CAGraphState n₀ t) :
    nodeTriangleProcess n₀ i ω s = (nodeTriangleCount (ω s) ⟨i, h⟩ : ℝ) :=
  dite_eq_left h

/-- Evaluation of `nodeTriangleProcess` before vertex `i` is present (`n₀ + s ≤ i`). -/
theorem nodeTriangleProcess_of_le {n₀ i s : ℕ} (h : n₀ + s ≤ i)
    (ω : (t : ℕ) → CAGraphState n₀ t) :
    nodeTriangleProcess n₀ i ω s = 0 :=
  dite_eq_right (not_lt.mpr h)

/-- Nonnegativity of `nodeTriangleProcess`. -/
theorem nodeTriangleProcess_nonneg (n₀ i : ℕ) (ω : (t : ℕ) → CAGraphState n₀ t) (s : ℕ) :
    0 ≤ nodeTriangleProcess n₀ i ω s := by
  rw [nodeTriangleProcess_def]
  split_ifs <;> positivity

/-- Total triangle-count process $\Delta_s = \frac{1}{3} \sum_{v \in V_s} \Delta_{v, s} =
\mathrm{totalTriangleCountReal}(\omega_s)$ along a CA trajectory $\omega$. -/
noncomputable def totalTriangleProcess (n₀ : ℕ) (ω : (t : ℕ) → CAGraphState n₀ t)
    (s : ℕ) : ℝ :=
  totalTriangleCountReal (ω s)

/-- Definitional unfolding of `totalTriangleProcess`. -/
theorem totalTriangleProcess_def (n₀ : ℕ) (ω : (t : ℕ) → CAGraphState n₀ t) (s : ℕ) :
    totalTriangleProcess n₀ ω s = totalTriangleCountReal (ω s) :=
  rfl

/-- Decomposition of `totalTriangleProcess` at step `s` into $\frac{1}{3}$ times the sum of
`nodeTriangleProcess` over all vertices in `Fin (n₀ + s)`. -/
theorem totalTriangleProcess_eq_sum (n₀ : ℕ) (ω : (t : ℕ) → CAGraphState n₀ t) (s : ℕ) :
    totalTriangleProcess n₀ ω s =
      (1 / 3 : ℝ) * ∑ v : Fin (n₀ + s), nodeTriangleProcess n₀ v.1 ω s := by
  rw [totalTriangleProcess_def, totalTriangleCountReal_def, div_eq_inv_mul, one_div]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  exact (nodeTriangleProcess_of_lt v.isLt ω).symm

/-- Decomposition of `totalTriangleProcess` at step `s + 1` into existing vertices and the newly
appended vertex `n₀ + s`. -/
theorem totalTriangleProcess_succ_eq_sum (n₀ : ℕ) (ω : (t : ℕ) → CAGraphState n₀ t)
    (s : ℕ) :
    totalTriangleProcess n₀ ω (s + 1) =
      (1 / 3 : ℝ) * (∑ i : Fin (n₀ + s), nodeTriangleProcess n₀ i.1 ω (s + 1)) +
        (1 / 3 : ℝ) * nodeTriangleProcess n₀ (n₀ + s) ω (s + 1) := by
  rw [totalTriangleProcess_eq_sum n₀ ω (s + 1)]
  have hsum : (∑ v : Fin (n₀ + (s + 1)), nodeTriangleProcess n₀ v.1 ω (s + 1)) =
      (∑ i : Fin (n₀ + s), nodeTriangleProcess n₀ i.1 ω (s + 1)) +
        nodeTriangleProcess n₀ (n₀ + s) ω (s + 1) := by
    change (∑ v : Fin ((n₀ + s) + 1), nodeTriangleProcess n₀ v.1 ω (s + 1)) = _
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
  rw [hsum]
  ring

/-- Almost-sure step monotonicity of `nodeDegreeProcess`: $k_{i, s} \le k_{i, s+1}$ a.e. -/
theorem nodeDegreeProcess_mono_ae {n₀ : ℕ} (G₀ : CAGraphState n₀ 0) [DecidableRel G₀.Adj]
    {α ε : ℝ} (hε : 0 ≤ ε)
    (hdom₀ : (0 < ε ∧ 2 ≤ n₀) ∨ (ε = 0 ∧ 2 ≤ (activeClusteringVertices G₀).card))
    (i s : ℕ) :
    (fun ω ↦ nodeDegreeProcess n₀ i ω s) ≤ᵐ[caTrajMeasure G₀ α ε hε]
      fun ω ↦ nodeDegreeProcess n₀ i ω (s + 1) := by
  by_cases hi : i < n₀ + s
  · filter_upwards [ae_caTrajMeasure_domain_and_step G₀ hε hdom₀] with ω hreach
    obtain ⟨_, W, _, hω⟩ := hreach s
    rw [nodeDegreeProcess_of_lt hi ω, nodeDegreeProcess_of_lt (by omega : i < n₀ + (s + 1)) ω,
      hω]
    have hcast : (⟨i, by omega⟩ : Fin (n₀ + s + 1)) = (⟨i, hi⟩ : Fin (n₀ + s)).castSucc :=
      Fin.ext rfl
    rw [hcast]
    exact Nat.cast_le.mpr (by convert degree_le_degree_appendNode (ω s) W ⟨i, hi⟩)
  · refine ae_of_all _ fun ω ↦ ?_
    dsimp only
    rw [nodeDegreeProcess_of_le (not_lt.mp hi) ω]
    exact nodeDegreeProcess_nonneg n₀ i ω (s + 1)

/-- Almost-sure step monotonicity of `nodeTriangleProcess`: $\Delta_{i, s} \le \Delta_{i, s+1}$
a.e. -/
theorem nodeTriangleProcess_mono_ae {n₀ : ℕ} (G₀ : CAGraphState n₀ 0) [DecidableRel G₀.Adj]
    {α ε : ℝ} (hε : 0 ≤ ε)
    (hdom₀ : (0 < ε ∧ 2 ≤ n₀) ∨ (ε = 0 ∧ 2 ≤ (activeClusteringVertices G₀).card))
    (i s : ℕ) :
    (fun ω ↦ nodeTriangleProcess n₀ i ω s) ≤ᵐ[caTrajMeasure G₀ α ε hε]
      fun ω ↦ nodeTriangleProcess n₀ i ω (s + 1) := by
  by_cases hi : i < n₀ + s
  · filter_upwards [ae_caTrajMeasure_domain_and_step G₀ hε hdom₀] with ω hreach
    obtain ⟨_, W, _, hω⟩ := hreach s
    rw [nodeTriangleProcess_of_lt hi ω,
      nodeTriangleProcess_of_lt (by omega : i < n₀ + (s + 1)) ω, hω]
    have hcast : (⟨i, by omega⟩ : Fin (n₀ + s + 1)) = (⟨i, hi⟩ : Fin (n₀ + s)).castSucc :=
      Fin.ext rfl
    rw [hcast]
    exact Nat.cast_le.mpr
      (by convert nodeTriangleCount_le_nodeTriangleCount_appendNode (ω s) W ⟨i, hi⟩)
  · refine ae_of_all _ fun ω ↦ ?_
    dsimp only
    rw [nodeTriangleProcess_of_le (not_lt.mp hi) ω]
    exact nodeTriangleProcess_nonneg n₀ i ω (s + 1)

/-- Almost-sure step monotonicity of `totalTriangleProcess`: $\Delta_s \le \Delta_{s+1}$ a.e. -/
theorem totalTriangleProcess_mono_ae {n₀ : ℕ} (G₀ : CAGraphState n₀ 0) [DecidableRel G₀.Adj]
    {α ε : ℝ} (hε : 0 ≤ ε)
    (hdom₀ : (0 < ε ∧ 2 ≤ n₀) ∨ (ε = 0 ∧ 2 ≤ (activeClusteringVertices G₀).card))
    (s : ℕ) :
    (fun ω ↦ totalTriangleProcess n₀ ω s) ≤ᵐ[caTrajMeasure G₀ α ε hε]
      fun ω ↦ totalTriangleProcess n₀ ω (s + 1) := by
  filter_upwards [ae_caTrajMeasure_domain_and_step G₀ hε hdom₀] with ω hreach
  obtain ⟨_, W, _, hω⟩ := hreach s
  rw [totalTriangleProcess_def, totalTriangleProcess_def, hω]
  convert totalTriangleCountReal_le_appendNode (ω s) W using 2

private lemma sum_caPairPMF_mul_pair_indicator {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (α ε : ℝ) (hε : 0 ≤ ε)
    (hdom : (0 < ε ∧ 2 ≤ Fintype.card (Fin n)) ∨
      (ε = 0 ∧ 2 ≤ (activeClusteringVertices G).card))
    (v : Fin n) (S : Finset (Fin n)) (hS : S ⊆ Finset.univ.erase v) :
    (∑ W : Finset (Fin n), (caPairPMF G α ε hε hdom W).toReal *
        (∑ u ∈ S, if W = {v, u} then (1 : ℝ) else 0)) =
      ∑ u ∈ S, wswrPairProb (caProb G α ε) v u := by
  classical
  have hswap : (∑ W : Finset (Fin n), (caPairPMF G α ε hε hdom W).toReal *
      (∑ u ∈ S, if W = {v, u} then (1 : ℝ) else 0)) =
      ∑ u ∈ S, ∑ W : Finset (Fin n),
        if W = {v, u} then (caPairPMF G α ε hε hdom W).toReal else 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun W _ ↦ ?_
    split_ifs <;> simp
  rw [hswap]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hvu : v ≠ u := (Finset.mem_erase.mp (hS hu)).1.symm
  rw [Finset.sum_ite_eq' Finset.univ {v, u} (fun W ↦ (caPairPMF G α ε hε hdom W).toReal)]
  simp only [Finset.mem_univ, ↓reduceIte, caPairPMF_apply G α ε hε hdom hvu]
  exact ENNReal.toReal_ofReal (wswrPairProb_nonneg (caProb_nonneg G hε)
    (caProb_lt_one G α hε hdom) v u)

private lemma mem_pair_iff_sum_erase {V : Type*} [Fintype V] [DecidableEq V]
    {W : Finset V} (hW : W.card = 2) (v : V) :
    (if v ∈ W then (1 : ℝ) else 0) =
      ∑ u ∈ Finset.univ.erase v, if W = {v, u} then (1 : ℝ) else 0 := by
  by_cases hv : v ∈ W
  · simp only [hv, ↓reduceIte]
    have herase : (W.erase v).card = 1 := by
      rw [Finset.card_erase_of_mem hv, hW]
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp herase
    have hvu : v ≠ u := by
      intro hveq
      subst hveq
      have hmem : v ∈ W.erase v := by
        rw [hu]
        exact Finset.mem_singleton_self v
      exact (Finset.mem_erase.mp hmem).1 rfl
    have hW_eq : W = {v, u} := by
      rw [← Finset.insert_erase hv, hu]
    have hu_mem : u ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨hvu.symm, Finset.mem_univ u⟩
    have huniq : ∀ u' ∈ Finset.univ.erase v, (W = {v, u'}) ↔ u' = u := by
      intro u' hu'
      constructor
      · intro hW'
        have hu'_mem : u' ∈ W.erase v := by
          refine Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu').1, ?_⟩
          rw [hW']
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self u')
        rw [hu] at hu'_mem
        exact Finset.mem_singleton.mp hu'_mem
      · rintro rfl
        exact hW_eq
    have hcongr : (∑ u' ∈ Finset.univ.erase v, if W = {v, u'} then (1 : ℝ) else 0) =
        ∑ u' ∈ Finset.univ.erase v, if u' = u then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun u' hu' ↦ if_congr (huniq u' hu') rfl rfl
    rw [hcongr, Finset.sum_ite_eq' (Finset.univ.erase v) u (fun _ ↦ (1 : ℝ))]
    simp [hu_mem]
  · simp only [hv, ↓reduceIte]
    refine (Finset.sum_eq_zero fun u _ ↦ ?_).symm
    have hne : W ≠ {v, u} := fun hW' ↦ hv (hW' ▸ Finset.mem_insert_self v {u})
    simp [hne]

private lemma filter_adj_card_iff_sum_neighbor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {W : Finset V} (hW : W.card = 2) (v : V) :
    (if v ∈ W then ((W.filter (G.Adj v)).card : ℝ) else 0) =
      ∑ u ∈ G.neighborFinset v, if W = {v, u} then (1 : ℝ) else 0 := by
  by_cases hv : v ∈ W
  · simp only [hv, ↓reduceIte]
    have herase : (W.erase v).card = 1 := by
      rw [Finset.card_erase_of_mem hv, hW]
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp herase
    have hW_eq : W = {v, u} := by
      rw [← Finset.insert_erase hv, hu]
    by_cases hadj : G.Adj v u
    · have hu_mem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr hadj
      have hfilt : W.filter (G.Adj v) = {u} := by
        rw [hW_eq]
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hx_eq | hx_eq, hx⟩
          · rw [hx_eq] at hx
            exact False.elim (G.loopless.irrefl v hx)
          · exact hx_eq
        · rintro rfl
          exact ⟨Or.inr rfl, hadj⟩
      have huniq : ∀ u' ∈ G.neighborFinset v, (W = {v, u'}) ↔ u' = u := by
        intro u' hu'
        constructor
        · intro hW'
          have hu'_mem : u' ∈ W.erase v := by
            refine Finset.mem_erase.mpr
              ⟨(G.ne_of_adj ((G.mem_neighborFinset v u').mp hu')).symm, ?_⟩
            rw [hW']
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self u')
          rw [hu] at hu'_mem
          exact Finset.mem_singleton.mp hu'_mem
        · rintro rfl
          exact hW_eq
      have hcongr : (∑ u' ∈ G.neighborFinset v, if W = {v, u'} then (1 : ℝ) else 0) =
          ∑ u' ∈ G.neighborFinset v, if u' = u then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun u' hu' ↦ if_congr (huniq u' hu') rfl rfl
      rw [hfilt, Finset.card_singleton, Nat.cast_one, hcongr,
        Finset.sum_ite_eq' (G.neighborFinset v) u (fun _ ↦ (1 : ℝ))]
      simp [hu_mem]
    · have hfilt : W.filter (G.Adj v) = ∅ := by
        rw [hW_eq]
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, not_and]
        rintro (hx_eq | hx_eq) hx
        · rw [hx_eq] at hx
          exact G.loopless.irrefl v hx
        · rw [hx_eq] at hx
          exact hadj hx
      have hnone : ∀ u' ∈ G.neighborFinset v, W ≠ {v, u'} := by
        intro u' hu' hW'
        have hu'_mem : u' ∈ W.erase v := by
          refine Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset v u').mp hu')).symm, ?_⟩
          rw [hW']
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self u')
        rw [hu, Finset.mem_singleton] at hu'_mem
        subst hu'_mem
        exact hadj ((G.mem_neighborFinset v u').mp hu')
      rw [hfilt, Finset.card_empty, Nat.cast_zero]
      refine (Finset.sum_eq_zero fun u' hu' ↦ ?_).symm
      simp [hnone u' hu']
  · simp only [hv, ↓reduceIte]
    refine (Finset.sum_eq_zero fun u _ ↦ ?_).symm
    have hne : W ≠ {v, u} := fun hW' ↦ hv (hW' ▸ Finset.mem_insert_self v {u})
    simp [hne]

private lemma sum_caStepPMF_mul_appendNode {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (α ε : ℝ) (hε : 0 ≤ ε)
    (hdom : (0 < ε ∧ 2 ≤ Fintype.card (Fin n)) ∨
      (ε = 0 ∧ 2 ≤ (activeClusteringVertices G).card))
    (ψ : SimpleGraph (Fin (n + 1)) → ℝ) :
    (∑ g : SimpleGraph (Fin (n + 1)), (caStepPMF G α ε hε hdom g).toReal * ψ g) =
      ∑ W : Finset (Fin n), (caPairPMF G α ε hε hdom W).toReal * ψ (appendNode G W) := by
  classical
  have h1 : (∑ g : SimpleGraph (Fin (n + 1)), (caStepPMF G α ε hε hdom g).toReal * ψ g) =
      ∫ g, ψ g ∂(caStepPMF G α ε hε hdom).toMeasure := by
    rw [PMF.integral_eq_sum]
    simp [smul_eq_mul]
  have h2 : ∫ g, ψ g ∂(caStepPMF G α ε hε hdom).toMeasure =
      ∫ W, ψ (appendNode G W) ∂(caPairPMF G α ε hε hdom).toMeasure := by
    rw [caStepPMF_def, ← PMF.toMeasure_map _ _ Measurable.of_discrete,
      integral_map Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aestronglyMeasurable]
  have h3 : ∫ W, ψ (appendNode G W) ∂(caPairPMF G α ε hε hdom).toMeasure =
      ∑ W : Finset (Fin n), (caPairPMF G α ε hε hdom W).toReal * ψ (appendNode G W) := by
    rw [PMF.integral_eq_sum]
    simp [smul_eq_mul]
  exact h1.trans (h2.trans h3)

private lemma sum_caPairPMF_toReal_eq_one {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (α ε : ℝ) (hε : 0 ≤ ε)
    (hdom : (0 < ε ∧ 2 ≤ Fintype.card (Fin n)) ∨
      (ε = 0 ∧ 2 ≤ (activeClusteringVertices G).card)) :
    (∑ W : Finset (Fin n), (caPairPMF G α ε hε hdom W).toReal) = 1 := by
  have h1 : (∑ W : Finset (Fin n), (caPairPMF G α ε hε hdom W).toReal) =
      ∫ _ : Finset (Fin n), (1 : ℝ) ∂(caPairPMF G α ε hε hdom).toMeasure := by
    rw [PMF.integral_eq_sum]
    simp
  rw [h1, integral_const, smul_eq_mul, mul_one, measureReal_def]
  simp

/-- Conditional expectation increment identity for `nodeDegreeProcess`: for an existing vertex
`i < n₀ + s`, the conditional expectation of `nodeDegreeProcess n₀ i · (s + 1)` given
`caFiltration n₀ s` equals `nodeDegreeProcess n₀ i ω s + p^{(1)}_{i, s+1}` a.e. -/
theorem condExp_nodeDegreeProcess_succ {n₀ : ℕ} (G₀ : CAGraphState n₀ 0) [DecidableRel G₀.Adj]
    {α ε : ℝ} (hε : 0 ≤ ε)
    (hdom₀ : (0 < ε ∧ 2 ≤ n₀) ∨ (ε = 0 ∧ 2 ≤ (activeClusteringVertices G₀).card))
    {i s : ℕ} (h : i < n₀ + s) :
    (caTrajMeasure G₀ α ε hε)[(fun ω ↦ nodeDegreeProcess n₀ i ω (s + 1)) | caFiltration n₀ s]
      =ᵐ[caTrajMeasure G₀ α ε hε]
      fun ω ↦ nodeDegreeProcess n₀ i ω s +
        caProb (ω s) α ε ⟨i, h⟩ *
          (1 + ∑ j ∈ Finset.univ.erase ⟨i, h⟩,
            caProb (ω s) α ε j / (1 - caProb (ω s) α ε j)) := by
  classical
  have hcast : (⟨i, by omega⟩ : Fin (n₀ + s + 1)) = (⟨i, h⟩ : Fin (n₀ + s)).castSucc :=
    Fin.ext rfl
  have hfun : (fun ω : (t : ℕ) → CAGraphState n₀ t ↦ nodeDegreeProcess n₀ i ω (s + 1)) =
      fun ω ↦ ((ω (s + 1)).degree (⟨i, h⟩ : Fin (n₀ + s)).castSucc : ℝ) := by
    ext ω
    rw [nodeDegreeProcess_of_lt (by omega : i < n₀ + (s + 1)) ω, hcast]
  rw [hfun]
  filter_upwards [condExp_caTrajMeasure_step G₀ α ε hε s
      (fun _ g ↦ (g.degree (⟨i, h⟩ : Fin (n₀ + s)).castSucc : ℝ)),
    ae_caTrajMeasure_domain_and_step G₀ hε hdom₀] with ω hce hreach
  obtain ⟨hdom, _, _, _⟩ := hreach s
  have hsum : (∑ g : CAGraphState n₀ (s + 1),
      (caStepPMF (ω s) α ε hε hdom g).toReal *
        ((g.degree (⟨i, h⟩ : Fin (n₀ + s)).castSucc : ℝ))) =
      ∑ W : Finset (Fin (n₀ + s)),
        (caPairPMF (ω s) α ε hε hdom W).toReal *
          ((appendNode (ω s) W).degree (⟨i, h⟩ : Fin (n₀ + s)).castSucc : ℝ) := by
    convert sum_caStepPMF_mul_appendNode (ω s) α ε hε hdom _
  rw [hce, caTotalStepPMF_of_domain (ω s) α ε hε hdom, hsum, nodeDegreeProcess_of_lt h ω]
  let v : Fin (n₀ + s) := ⟨i, h⟩
  have hterm : ∀ W : Finset (Fin (n₀ + s)),
      (caPairPMF (ω s) α ε hε hdom W).toReal * ((appendNode (ω s) W).degree v.castSucc : ℝ) =
      (caPairPMF (ω s) α ε hε hdom W).toReal * ((ω s).degree v : ℝ) +
      (caPairPMF (ω s) α ε hε hdom W).toReal *
        (∑ u ∈ Finset.univ.erase v, if W = {v, u} then (1 : ℝ) else 0) := by
    intro W
    by_cases hW : W ∈ (caPairPMF (ω s) α ε hε hdom).support
    · have hcard := card_eq_two_of_mem_support_caPairPMF (ω s) α ε hε hdom hW
      have hdeg0 : (appendNode (ω s) W).degree v.castSucc =
          if v ∈ W then (ω s).degree v + 1 else (ω s).degree v := by
        convert degree_appendNode_castSucc (ω s) W v
      have hdeg : ((appendNode (ω s) W).degree v.castSucc : ℝ) =
          ((ω s).degree v : ℝ) + if v ∈ W then (1 : ℝ) else 0 := by
        rw [hdeg0]
        split_ifs <;> simp [add_comm]
      rw [hdeg, ← mem_pair_iff_sum_erase hcard v]
      split_ifs <;> simp [mul_add]
    · rw [PMF.mem_support_iff, not_not] at hW
      simp [hW]
  rw [Finset.sum_congr rfl fun W _ ↦ hterm W, Finset.sum_add_distrib, ← Finset.sum_mul,
    sum_caPairPMF_toReal_eq_one, one_mul,
    sum_caPairPMF_mul_pair_indicator (ω s) α ε hε hdom v (Finset.univ.erase v) Subset.rfl,
    sum_erase_wswrPairProb_eq (sum_caProb_eq_one (ω s) α hε (dom_nonempty_of_two_le (ω s) hdom))
      (caProb_lt_one (ω s) α (ε := ε) hε hdom) v]

/-- For a newly appended node `i` (`n₀ ≤ i`) at its birth transition `s = i - n₀`,
`nodeDegreeProcess n₀ i ω s = 0` everywhere and `nodeDegreeProcess n₀ i ω (s + 1) = 2` a.e. -/
theorem nodeDegreeProcess_newNode_step {n₀ : ℕ} (G₀ : CAGraphState n₀ 0) [DecidableRel G₀.Adj]
    {α ε : ℝ} (hε : 0 ≤ ε)
    (hdom₀ : (0 < ε ∧ 2 ≤ n₀) ∨ (ε = 0 ∧ 2 ≤ (activeClusteringVertices G₀).card))
    {i : ℕ} (hi : n₀ ≤ i) :
    (∀ ω, nodeDegreeProcess n₀ i ω (i - n₀) = 0) ∧
    (∀ᵐ ω ∂caTrajMeasure G₀ α ε hε, nodeDegreeProcess n₀ i ω (i - n₀ + 1) = 2) := by
  refine ⟨fun ω ↦ nodeDegreeProcess_of_le (by omega) ω, ?_⟩
  filter_upwards [ae_caTrajMeasure_domain_and_step G₀ hε hdom₀] with ω hreach
  obtain ⟨hdom, W, hW, hω⟩ := hreach (i - n₀)
  have hcard : W.card = 2 := card_eq_two_of_mem_support_caPairPMF (ω (i - n₀)) α ε hε hdom hW
  have hilt : i < n₀ + (i - n₀ + 1) := by omega
  rw [nodeDegreeProcess_of_lt hilt ω, hω]
  have hlast : (⟨i, hilt⟩ : Fin (n₀ + (i - n₀) + 1)) = Fin.last (n₀ + (i - n₀)) :=
    Fin.ext (by simp; omega)
  rw [hlast]
  trans ((W.card : ℕ) : ℝ)
  · convert congrArg (Nat.cast : ℕ → ℝ) (degree_appendNode_last (ω (i - n₀)) W)
  · rw [hcard]
    norm_num

/-- Conditional expectation increment identity for `nodeTriangleProcess`: for an existing vertex
`i < n₀ + s`, the conditional expectation of `nodeTriangleProcess n₀ i · (s + 1)` given
`caFiltration n₀ s` equals `nodeTriangleProcess n₀ i ω s + ∑ j ∈ (ω s).neighborFinset ⟨i, h⟩,
wswrPairProb (caProb (ω s) α ε) ⟨i, h⟩ j` ($p^{(2)}_{i, s+1}$) a.e. -/
theorem condExp_nodeTriangleProcess_succ {n₀ : ℕ} (G₀ : CAGraphState n₀ 0) [DecidableRel G₀.Adj]
    {α ε : ℝ} (hε : 0 ≤ ε)
    (hdom₀ : (0 < ε ∧ 2 ≤ n₀) ∨ (ε = 0 ∧ 2 ≤ (activeClusteringVertices G₀).card))
    {i s : ℕ} (h : i < n₀ + s) :
    (caTrajMeasure G₀ α ε hε)[(fun ω ↦ nodeTriangleProcess n₀ i ω (s + 1)) | caFiltration n₀ s]
      =ᵐ[caTrajMeasure G₀ α ε hε]
      fun ω ↦ nodeTriangleProcess n₀ i ω s +
        ∑ j ∈ (ω s).neighborFinset ⟨i, h⟩, wswrPairProb (caProb (ω s) α ε) ⟨i, h⟩ j := by
  classical
  have hcast : (⟨i, by omega⟩ : Fin (n₀ + s + 1)) = (⟨i, h⟩ : Fin (n₀ + s)).castSucc :=
    Fin.ext rfl
  have hfun : (fun ω : (t : ℕ) → CAGraphState n₀ t ↦ nodeTriangleProcess n₀ i ω (s + 1)) =
      fun ω ↦ (nodeTriangleCount (ω (s + 1)) (⟨i, h⟩ : Fin (n₀ + s)).castSucc : ℝ) := by
    ext ω
    rw [nodeTriangleProcess_of_lt (by omega : i < n₀ + (s + 1)) ω, hcast]
  rw [hfun]
  filter_upwards [condExp_caTrajMeasure_step G₀ α ε hε s
      (fun _ g ↦ (nodeTriangleCount g (⟨i, h⟩ : Fin (n₀ + s)).castSucc : ℝ)),
    ae_caTrajMeasure_domain_and_step G₀ hε hdom₀] with ω hce hreach
  obtain ⟨hdom, _, _, _⟩ := hreach s
  have hsum : (∑ g : CAGraphState n₀ (s + 1),
      (caStepPMF (ω s) α ε hε hdom g).toReal *
        (nodeTriangleCount g (⟨i, h⟩ : Fin (n₀ + s)).castSucc : ℝ)) =
      ∑ W : Finset (Fin (n₀ + s)),
        (caPairPMF (ω s) α ε hε hdom W).toReal *
          (nodeTriangleCount (appendNode (ω s) W) (⟨i, h⟩ : Fin (n₀ + s)).castSucc : ℝ) := by
    convert sum_caStepPMF_mul_appendNode (ω s) α ε hε hdom _
  rw [hce, caTotalStepPMF_of_domain (ω s) α ε hε hdom, hsum, nodeTriangleProcess_of_lt h ω]
  let v : Fin (n₀ + s) := ⟨i, h⟩
  have hterm : ∀ W : Finset (Fin (n₀ + s)),
      (caPairPMF (ω s) α ε hε hdom W).toReal *
        (nodeTriangleCount (appendNode (ω s) W) v.castSucc : ℝ) =
      (caPairPMF (ω s) α ε hε hdom W).toReal * (nodeTriangleCount (ω s) v : ℝ) +
      (caPairPMF (ω s) α ε hε hdom W).toReal *
        (∑ u ∈ (ω s).neighborFinset v, if W = {v, u} then (1 : ℝ) else 0) := by
    intro W
    by_cases hW : W ∈ (caPairPMF (ω s) α ε hε hdom).support
    · have hcard := card_eq_two_of_mem_support_caPairPMF (ω s) α ε hε hdom hW
      have hnt0 : nodeTriangleCount (appendNode (ω s) W) v.castSucc =
          nodeTriangleCount (ω s) v + if v ∈ W then (W.filter ((ω s).Adj v)).card else 0 := by
        convert nodeTriangleCount_appendNode_castSucc (ω s) W v
      have hnt : (nodeTriangleCount (appendNode (ω s) W) v.castSucc : ℝ) =
          (nodeTriangleCount (ω s) v : ℝ) +
            if v ∈ W then ((W.filter ((ω s).Adj v)).card : ℝ) else 0 := by
        rw [hnt0, Nat.cast_add]
        split_ifs <;> simp
      rw [hnt, ← filter_adj_card_iff_sum_neighbor (ω s) hcard v]
      split_ifs <;> simp [mul_add]
    · rw [PMF.mem_support_iff, not_not] at hW
      simp [hW]
  have hsub_neigh : (ω s).neighborFinset v ⊆ Finset.univ.erase v := by
    intro u hu
    exact Finset.mem_erase.mpr ⟨((ω s).ne_of_adj ((ω s).mem_neighborFinset v u |>.mp hu)).symm,
      Finset.mem_univ u⟩
  rw [Finset.sum_congr rfl fun W _ ↦ hterm W, Finset.sum_add_distrib, ← Finset.sum_mul,
    sum_caPairPMF_toReal_eq_one, one_mul,
    sum_caPairPMF_mul_pair_indicator (ω s) α ε hε hdom v ((ω s).neighborFinset v) hsub_neigh]

/-- For the newly appended node `i = n₀ + s` at step `s + 1`,
`0 ≤ nodeTriangleProcess n₀ (n₀ + s) ω (s + 1) ≤ 1` holds almost surely. -/
theorem nodeTriangleProcess_newNode_bounds {n₀ : ℕ} (G₀ : CAGraphState n₀ 0) [DecidableRel G₀.Adj]
    {α ε : ℝ} (hε : 0 ≤ ε)
    (hdom₀ : (0 < ε ∧ 2 ≤ n₀) ∨ (ε = 0 ∧ 2 ≤ (activeClusteringVertices G₀).card))
    (s : ℕ) :
    ∀ᵐ ω ∂caTrajMeasure G₀ α ε hε,
      0 ≤ nodeTriangleProcess n₀ (n₀ + s) ω (s + 1) ∧
        nodeTriangleProcess n₀ (n₀ + s) ω (s + 1) ≤ 1 := by
  filter_upwards [ae_caTrajMeasure_domain_and_step G₀ hε hdom₀] with ω hreach
  obtain ⟨hdom, W, hW, hω⟩ := hreach s
  have hcard : W.card = 2 := card_eq_two_of_mem_support_caPairPMF (ω s) α ε hε hdom hW
  obtain ⟨j₁, j₂, hne, rfl⟩ := Finset.card_eq_two.mp hcard
  have hilt : n₀ + s < n₀ + (s + 1) := by omega
  rw [nodeTriangleProcess_of_lt hilt ω, hω]
  have hlast : (⟨n₀ + s, hilt⟩ : Fin (n₀ + s + 1)) = Fin.last (n₀ + s) := Fin.ext rfl
  rw [hlast]
  have h0 : (0 : ℝ) ≤ if (ω s).Adj j₁ j₂ then 1 else 0 := by split_ifs <;> norm_num
  have h1 : (if (ω s).Adj j₁ j₂ then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
  refine ⟨le_of_le_of_eq h0 ?_, le_of_eq_of_le ?_ h1⟩
  · convert (congrArg (Nat.cast : ℕ → ℝ) (nodeTriangleCount_appendNode_pair_last (ω s) hne)).symm
    split_ifs <;> simp
  · convert congrArg (Nat.cast : ℕ → ℝ) (nodeTriangleCount_appendNode_pair_last (ω s) hne)
    split_ifs <;> simp

private lemma integrable_nodeTriangleProcess {n₀ : ℕ} (G₀ : CAGraphState n₀ 0)
    (α ε : ℝ) (hε : 0 ≤ ε) (i s : ℕ) :
    Integrable (fun ω ↦ nodeTriangleProcess n₀ i ω s) (caTrajMeasure G₀ α ε hε) := by
  have hadp : StronglyMeasurable[caFiltration n₀ s] (fun ω ↦ nodeTriangleProcess n₀ i ω s) :=
    stronglyMeasurable_comp_frestrictLe
      (fun hist : (k : Finset.Iic s) → CAGraphState n₀ k ↦
        if h : i < n₀ + s then
          (nodeTriangleCount (hist ⟨s, Finset.mem_Iic.mpr le_rfl⟩) ⟨i, h⟩ : ℝ)
        else 0)
  obtain ⟨C, hC⟩ := Finite.exists_le
    (fun g : CAGraphState n₀ s ↦
      ‖if h : i < n₀ + s then (nodeTriangleCount g ⟨i, h⟩ : ℝ) else 0‖)
  exact Integrable.of_bound (hadp.mono (caFiltration n₀ |>.le s)).aestronglyMeasurable
    C (ae_of_all _ fun ω ↦ hC (ω s))

private lemma condExp_totalTriangleProcess_succ_aux {n₀ : ℕ}
    (μ : Measure ((t : ℕ) → CAGraphState n₀ t)) (s : ℕ)
    (hint : ∀ i : ℕ, Integrable (fun ω ↦ nodeTriangleProcess n₀ i ω (s + 1)) μ) :
    μ[(fun ω ↦ totalTriangleProcess n₀ ω (s + 1)) | caFiltration n₀ s] =ᵐ[μ]
      fun ω ↦ (1 / 3 : ℝ) *
          (∑ i : Fin (n₀ + s),
            μ[(fun ω' ↦ nodeTriangleProcess n₀ i.1 ω' (s + 1)) | caFiltration n₀ s] ω) +
        (1 / 3 : ℝ) *
          μ[(fun ω' ↦ nodeTriangleProcess n₀ (n₀ + s) ω' (s + 1)) | caFiltration n₀ s] ω := by
  have hfun : (fun ω : (t : ℕ) → CAGraphState n₀ t ↦ totalTriangleProcess n₀ ω (s + 1)) =
      (fun ω ↦ (1 / 3 : ℝ) • ∑ i : Fin (n₀ + s), nodeTriangleProcess n₀ i.1 ω (s + 1)) +
      (fun ω ↦ (1 / 3 : ℝ) • nodeTriangleProcess n₀ (n₀ + s) ω (s + 1)) := by
    ext ω
    simp only [Pi.add_apply, smul_eq_mul]
    exact totalTriangleProcess_succ_eq_sum n₀ ω s
  have hint_sum : Integrable (fun ω ↦ ∑ i : Fin (n₀ + s), nodeTriangleProcess n₀ i.1 ω (s + 1)) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ hint i.1
  have h1 : μ[(fun ω ↦ totalTriangleProcess n₀ ω (s + 1)) | caFiltration n₀ s] =ᵐ[μ]
      μ[(fun ω ↦ (1 / 3 : ℝ) • ∑ i : Fin (n₀ + s), nodeTriangleProcess n₀ i.1 ω (s + 1)) |
        caFiltration n₀ s] +
      μ[(fun ω ↦ (1 / 3 : ℝ) • nodeTriangleProcess n₀ (n₀ + s) ω (s + 1)) |
        caFiltration n₀ s] := by
    refine (condExp_congr_ae (EventuallyEq.of_eq hfun)).trans ?_
    exact condExp_add (hint_sum.smul (1 / 3 : ℝ)) ((hint (n₀ + s)).smul (1 / 3 : ℝ))
      (caFiltration n₀ s)
  have hsum_fn : (fun ω ↦ ∑ i : Fin (n₀ + s), nodeTriangleProcess n₀ i.1 ω (s + 1)) =
      ∑ i : Fin (n₀ + s), fun ω ↦ nodeTriangleProcess n₀ i.1 ω (s + 1) := by
    ext ω
    simp
  have h2 : μ[(fun ω ↦ (1 / 3 : ℝ) • ∑ i : Fin (n₀ + s), nodeTriangleProcess n₀ i.1 ω (s + 1)) |
      caFiltration n₀ s] =ᵐ[μ]
      (1 / 3 : ℝ) • ∑ i : Fin (n₀ + s),
        μ[(fun ω ↦ nodeTriangleProcess n₀ i.1 ω (s + 1)) | caFiltration n₀ s] := by
    refine (condExp_smul (1 / 3 : ℝ)
      (fun ω ↦ ∑ i : Fin (n₀ + s), nodeTriangleProcess n₀ i.1 ω (s + 1))
      (caFiltration n₀ s)).trans ?_
    rw [hsum_fn]
    exact (condExp_finsetSum (fun (i : Fin (n₀ + s)) _ ↦ hint i.1)
      (caFiltration n₀ s)).const_smul (1 / 3 : ℝ)
  have h3 : μ[(fun ω ↦ (1 / 3 : ℝ) • nodeTriangleProcess n₀ (n₀ + s) ω (s + 1)) |
      caFiltration n₀ s] =ᵐ[μ]
      (1 / 3 : ℝ) • μ[(fun ω ↦ nodeTriangleProcess n₀ (n₀ + s) ω (s + 1)) | caFiltration n₀ s] :=
    condExp_smul (1 / 3 : ℝ) (fun ω ↦ nodeTriangleProcess n₀ (n₀ + s) ω (s + 1))
      (caFiltration n₀ s)
  filter_upwards [h1, h2, h3] with ω hω1 hω2 hω3
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul] at hω1 hω2 hω3 ⊢
  rw [hω1, hω2, hω3]

/-- Conditional expectation decomposition identity for `totalTriangleProcess`:
$E(\Delta_{s+1} \mid \mathcal{F}_s) = \frac{1}{3} \sum_{i \in V_s} E(\Delta_{i, s+1} \mid
\mathcal{F}_s) + \frac{1}{3} E(\Delta_{\mathrm{new}, s+1} \mid \mathcal{F}_s)$ a.e. -/
theorem condExp_totalTriangleProcess_succ {n₀ : ℕ} (G₀ : CAGraphState n₀ 0)
    (α ε : ℝ) (hε : 0 ≤ ε) (s : ℕ) :
    (caTrajMeasure G₀ α ε hε)[(fun ω ↦ totalTriangleProcess n₀ ω (s + 1)) | caFiltration n₀ s]
      =ᵐ[caTrajMeasure G₀ α ε hε]
      fun ω ↦ (1 / 3 : ℝ) *
          (∑ i : Fin (n₀ + s),
            (caTrajMeasure G₀ α ε hε)[(fun ω' ↦ nodeTriangleProcess n₀ i.1 ω' (s + 1)) |
              caFiltration n₀ s] ω) +
        (1 / 3 : ℝ) *
          (caTrajMeasure G₀ α ε hε)[(fun ω' ↦ nodeTriangleProcess n₀ (n₀ + s) ω' (s + 1)) |
            caFiltration n₀ s] ω :=
  condExp_totalTriangleProcess_succ_aux (caTrajMeasure G₀ α ε hε) s
    (fun i ↦ integrable_nodeTriangleProcess G₀ α ε hε i (s + 1))

private lemma submartingale_of_factor_mono_ae {n₀ : ℕ}
    (μ : Measure ((t : ℕ) → CAGraphState n₀ t)) [IsFiniteMeasure μ]
    (φ : (s : ℕ) → CAGraphState n₀ s → ℝ)
    (hmono : ∀ s : ℕ, (fun ω ↦ φ s (ω s)) ≤ᵐ[μ] fun ω ↦ φ (s + 1) (ω (s + 1))) :
    Submartingale (fun s ω ↦ φ s (ω s)) (caFiltration n₀) μ := by
  have hadp : StronglyAdapted (caFiltration n₀) (fun s ω ↦ φ s (ω s)) := by
    intro s
    exact stronglyMeasurable_comp_frestrictLe
      (fun hist : (k : Finset.Iic s) → CAGraphState n₀ k ↦
        φ s (hist ⟨s, Finset.mem_Iic.mpr le_rfl⟩))
  have hint : ∀ s : ℕ, Integrable (fun ω ↦ φ s (ω s)) μ := by
    intro s
    obtain ⟨C, hC⟩ := Finite.exists_le (fun g : CAGraphState n₀ s ↦ ‖φ s g‖)
    exact Integrable.of_bound ((hadp s).mono (caFiltration n₀ |>.le s)).aestronglyMeasurable
      C (ae_of_all μ fun ω ↦ hC (ω s))
  refine submartingale_nat hadp hint fun s ↦ ?_
  have hce : (fun ω ↦ φ s (ω s)) =ᵐ[μ] μ[fun ω ↦ φ s (ω s) | caFiltration n₀ s] :=
    EventuallyEq.of_eq
      (condExp_of_stronglyMeasurable (caFiltration n₀ |>.le s) (hadp s) (hint s)).symm
  exact hce.le.trans (condExp_mono (hint s) (hint (s + 1)) (hmono s))

/-- For any fixed node `i : ℕ` (whether an initial node `i < n₀` or a node appended during the
evolution `n₀ ≤ i`), the node degree process `(k_{i, s}, \mathcal{F}_s)_{s \ge 0}` is a
submartingale under `caTrajMeasure G₀ α ε hε`. -/
theorem prop2_nodeDegree_submartingale {n₀ : ℕ} (G₀ : CAGraphState n₀ 0) [DecidableRel G₀.Adj]
    {α ε : ℝ} (hα : 0 ≤ α) (hε : 0 ≤ ε)
    (hdom₀ : (0 < ε ∧ 2 ≤ n₀) ∨ (ε = 0 ∧ 2 ≤ (activeClusteringVertices G₀).card))
    (i : ℕ) :
    MeasureTheory.Submartingale (fun s ω ↦ nodeDegreeProcess n₀ i ω s) (caFiltration n₀)
      (caTrajMeasure G₀ α ε hε) := by
  rcases eq_or_lt_of_le hα with rfl | _
  · exact submartingale_of_factor_mono_ae (caTrajMeasure G₀ 0 ε hε)
      (fun s g ↦ if h : i < n₀ + s then (g.degree ⟨i, h⟩ : ℝ) else 0)
      (nodeDegreeProcess_mono_ae G₀ hε hdom₀ i)
  · exact submartingale_of_factor_mono_ae (caTrajMeasure G₀ α ε hε)
      (fun s g ↦ if h : i < n₀ + s then (g.degree ⟨i, h⟩ : ℝ) else 0)
      (nodeDegreeProcess_mono_ae G₀ hε hdom₀ i)

/-- For any fixed node `i : ℕ` (whether an initial node `i < n₀` or a node appended during the
evolution `n₀ ≤ i`), the node triangle-count process `(\Delta_{i, s}, \mathcal{F}_s)_{s \ge 0}` is
a submartingale under `caTrajMeasure G₀ α ε hε`. -/
theorem prop3_nodeTriangle_submartingale {n₀ : ℕ} (G₀ : CAGraphState n₀ 0) [DecidableRel G₀.Adj]
    {α ε : ℝ} (hα : 0 ≤ α) (hε : 0 ≤ ε)
    (hdom₀ : (0 < ε ∧ 2 ≤ n₀) ∨ (ε = 0 ∧ 2 ≤ (activeClusteringVertices G₀).card))
    (i : ℕ) :
    MeasureTheory.Submartingale (fun s ω ↦ nodeTriangleProcess n₀ i ω s) (caFiltration n₀)
      (caTrajMeasure G₀ α ε hε) := by
  rcases eq_or_lt_of_le hα with rfl | _
  · exact submartingale_of_factor_mono_ae (caTrajMeasure G₀ 0 ε hε)
      (fun s g ↦ if h : i < n₀ + s then (nodeTriangleCount g ⟨i, h⟩ : ℝ) else 0)
      (nodeTriangleProcess_mono_ae G₀ hε hdom₀ i)
  · exact submartingale_of_factor_mono_ae (caTrajMeasure G₀ α ε hε)
      (fun s g ↦ if h : i < n₀ + s then (nodeTriangleCount g ⟨i, h⟩ : ℝ) else 0)
      (nodeTriangleProcess_mono_ae G₀ hε hdom₀ i)

/-- The total triangle-count process `(\Delta_s, \mathcal{F}_s)_{s \ge 0}` is a submartingale
under `caTrajMeasure G₀ α ε hε`. -/
theorem cor3_2_totalTriangle_submartingale {n₀ : ℕ} (G₀ : CAGraphState n₀ 0)
    [DecidableRel G₀.Adj] {α ε : ℝ} (hα : 0 ≤ α) (hε : 0 ≤ ε)
    (hdom₀ : (0 < ε ∧ 2 ≤ n₀) ∨ (ε = 0 ∧ 2 ≤ (activeClusteringVertices G₀).card)) :
    MeasureTheory.Submartingale (fun s ω ↦ totalTriangleProcess n₀ ω s) (caFiltration n₀)
      (caTrajMeasure G₀ α ε hε) := by
  rcases eq_or_lt_of_le hα with rfl | _
  · exact submartingale_of_factor_mono_ae (caTrajMeasure G₀ 0 ε hε)
      (fun _ g ↦ totalTriangleCountReal g)
      (totalTriangleProcess_mono_ae G₀ hε hdom₀)
  · exact submartingale_of_factor_mono_ae (caTrajMeasure G₀ α ε hε)
      (fun _ g ↦ totalTriangleCountReal g)
      (totalTriangleProcess_mono_ae G₀ hε hdom₀)

end NodeObservablesAndSubmartingales

section ErratumAndIntendedDomainWitness

private lemma completeGraph_nodeTriangleCount_pos (n : ℕ) (hn : 3 ≤ n) (v : Fin n) :
    0 < nodeTriangleCount (⊤ : SimpleGraph (Fin n)) v := by
  classical
  rw [nodeTriangleCount_eq_card_cliqueFinset, Finset.card_pos]
  have herase : 2 ≤ (Finset.univ.erase v).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨u, w, hu, hw, huw⟩ :=
    Finset.one_lt_card_iff.mp (by omega : 1 < (Finset.univ.erase v).card)
  have huv : u ≠ v := (Finset.mem_erase.mp hu).1
  have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
  have hclique : (⊤ : SimpleGraph (Fin n)).IsNClique 3 {v, u, w} := by
    rw [is3Clique_iff]
    exact ⟨v, u, w, huv.symm, hwv.symm, huw, rfl⟩
  exact ⟨{v, u, w},
    Finset.mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr hclique, Finset.mem_insert_self v {u, w}⟩⟩

/-- For $n \ge 3$, every vertex of $K_n = (\top : \mathrm{SimpleGraph}\ (\mathrm{Fin}\ n))$ belongs
to `activeClusteringVertices`, so `activeClusteringVertices` has cardinality $n$. -/
theorem completeGraph_activeClusteringVertices_card (n : ℕ) (hn : 3 ≤ n) :
    (activeClusteringVertices (⊤ : SimpleGraph (Fin n))).card = n := by
  have huniv : activeClusteringVertices (⊤ : SimpleGraph (Fin n)) = Finset.univ := by
    ext v
    simp only [Finset.mem_univ, iff_true]
    exact (mem_activeClusteringVertices_iff_nodeTriangleCount_pos _ v).mpr
      (completeGraph_nodeTriangleCount_pos n hn v)
  rw [huniv, Finset.card_univ, Fintype.card_fin]

/-- For $n \ge 3$ and any $\epsilon \ge 0$, $K_n = (\top : \mathrm{SimpleGraph}\ (\mathrm{Fin}\ n))$
satisfies the standing CA domain condition. -/
theorem completeGraph_domain_holds (n : ℕ) (hn : 3 ≤ n) {ε : ℝ} (hε : 0 ≤ ε) :
    (0 < ε ∧ 2 ≤ n) ∨
      (ε = 0 ∧ 2 ≤ (activeClusteringVertices (⊤ : SimpleGraph (Fin n))).card) := by
  rcases eq_or_lt_of_le hε with rfl | hεpos
  · exact Or.inr ⟨rfl, by rw [completeGraph_activeClusteringVertices_card n hn]; omega⟩
  · exact Or.inl ⟨hεpos, by omega⟩

private lemma completeGraph_three_totalTriangleCountReal :
    totalTriangleCountReal (⊤ : SimpleGraph (Fin 3)) = 1 := by
  classical
  rw [totalTriangleCountReal_eq_card_cliqueFinset]
  have hcl : ((⊤ : SimpleGraph (Fin 3)).cliqueFinset 3) = {Finset.univ} := by
    ext T
    simp only [mem_cliqueFinset_iff, Finset.mem_singleton]
    constructor
    · intro hT
      exact Finset.eq_univ_of_card T (by rw [hT.card_eq, Fintype.card_fin])
    · rintro rfl
      rw [is3Clique_iff]
      refine ⟨0, 1, 2, by decide, by decide, by decide, ?_⟩
      ext x
      fin_cases x <;> simp
  rw [hcl, Finset.card_singleton, Nat.cast_one]

private lemma appendixA6_omitted_third_counterexample_aux {α ε : ℝ} (hε : 0 ≤ ε)
    (G₀ : CAGraphState 3 0) (hG₀ : G₀ = (⊤ : SimpleGraph (Fin 3)))
    (μ : Measure ((t : ℕ) → CAGraphState 3 t)) (hμ : μ = caTrajMeasure G₀ α ε hε) :
    (μ[(fun ω ↦ totalTriangleProcess 3 ω 1) | caFiltration 3 0] =ᵐ[μ] fun _ ↦ (2 : ℝ)) ∧
    ((fun ω ↦ (1 / 3 : ℝ) *
        (∑ i : Fin 3, μ[(fun ω' ↦ nodeTriangleProcess 3 i.1 ω' 1) | caFiltration 3 0] ω) +
        μ[(fun ω' ↦ nodeTriangleProcess 3 3 ω' 1) | caFiltration 3 0] ω) =ᵐ[μ]
      fun _ ↦ (8 / 3 : ℝ)) ∧
    (∀ᵐ ω ∂μ, μ[(fun ω' ↦ totalTriangleProcess 3 ω' 1) | caFiltration 3 0] ω ≠
      (1 / 3 : ℝ) *
        (∑ i : Fin 3, μ[(fun ω' ↦ nodeTriangleProcess 3 i.1 ω' 1) | caFiltration 3 0] ω) +
        μ[(fun ω' ↦ nodeTriangleProcess 3 3 ω' 1) | caFiltration 3 0] ω) := by
  have : IsProbabilityMeasure μ := by
    rw [hμ]
    infer_instance
  have hdom₀ : (0 < ε ∧ 2 ≤ 3) ∨ (ε = 0 ∧ 2 ≤ (activeClusteringVertices G₀).card) := by
    subst hG₀
    convert completeGraph_domain_holds 3 le_rfl hε
  have htot1 : (fun ω ↦ totalTriangleProcess 3 ω 1) =ᵐ[μ] fun _ ↦ (2 : ℝ) := by
    rw [hμ]
    filter_upwards [ae_caTrajMeasure_zero G₀ α ε hε,
      ae_caTrajMeasure_domain_and_step G₀ hε hdom₀] with ω h0 hreach
    obtain ⟨hdom, W, hW, h1⟩ := hreach 0
    have hcard : W.card = 2 := card_eq_two_of_mem_support_caPairPMF (ω 0) α ε hε hdom hW
    obtain ⟨j₁, j₂, hne, rfl⟩ := Finset.card_eq_two.mp hcard
    rw [totalTriangleProcess_def, h1]
    trans (totalTriangleCountReal G₀ +
        ((G₀.induce (({j₁, j₂} : Finset (Fin 3)) : Set (Fin 3))).edgeFinset.card : ℝ))
    · rw [h0]
      have happ := totalTriangleCountReal_appendNode G₀ {j₁, j₂}
      convert happ using 2
    · have htri3 : totalTriangleCountReal G₀ = 1 := by
        subst hG₀
        convert completeGraph_three_totalTriangleCountReal
      have hedge : ((G₀.induce (({j₁, j₂} : Finset (Fin 3)) : Set (Fin 3))).edgeFinset.card : ℝ) =
          if G₀.Adj j₁ j₂ then 1 else 0 := by
        have h0' : (G₀.induce (({j₁, j₂} : Finset (Fin 3)) : Set (Fin 3))).edgeFinset.card =
            if G₀.Adj j₁ j₂ then 1 else 0 := by
          convert card_edgeFinset_induce_pair G₀ hne
        rw [h0']
        split_ifs <;> simp
      rw [htri3, hedge]
      have hadj : G₀.Adj j₁ j₂ := by
        subst hG₀
        exact hne
      simp only [hadj, ↓reduceIte]
      norm_num
  have hnew1 : (fun ω ↦ nodeTriangleProcess 3 3 ω 1) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
    rw [hμ]
    filter_upwards [ae_caTrajMeasure_zero G₀ α ε hε,
      ae_caTrajMeasure_domain_and_step G₀ hε hdom₀] with ω h0 hreach
    obtain ⟨hdom, W, hW, h1⟩ := hreach 0
    have hcard : W.card = 2 := card_eq_two_of_mem_support_caPairPMF (ω 0) α ε hε hdom hW
    obtain ⟨j₁, j₂, hne, rfl⟩ := Finset.card_eq_two.mp hcard
    have hilt : 3 < 3 + 1 := by omega
    rw [nodeTriangleProcess_of_lt hilt ω, h1]
    have hlast : (⟨3, hilt⟩ : Fin (3 + 1)) = Fin.last 3 := Fin.ext rfl
    rw [hlast]
    trans (if G₀.Adj j₁ j₂ then (1 : ℝ) else 0)
    · rw [h0]
      convert congrArg (Nat.cast : ℕ → ℝ) (nodeTriangleCount_appendNode_pair_last G₀ hne)
      split_ifs <;> simp
    · have hadj : G₀.Adj j₁ j₂ := by
        subst hG₀
        exact hne
      simp [hadj]
  have hce_tot : μ[(fun ω ↦ totalTriangleProcess 3 ω 1) | caFiltration 3 0] =ᵐ[μ]
      fun _ ↦ (2 : ℝ) := by
    refine (condExp_congr_ae htot1).trans ?_
    rw [condExp_const (caFiltration 3 |>.le 0)]
  have hce_new : μ[(fun ω ↦ nodeTriangleProcess 3 3 ω 1) | caFiltration 3 0] =ᵐ[μ]
      fun _ ↦ (1 : ℝ) := by
    refine (condExp_congr_ae hnew1).trans ?_
    rw [condExp_const (caFiltration 3 |>.le 0)]
  have hprinted : (fun ω ↦ (1 / 3 : ℝ) *
      (∑ i : Fin 3, μ[(fun ω' ↦ nodeTriangleProcess 3 i.1 ω' 1) | caFiltration 3 0] ω) +
      μ[(fun ω' ↦ nodeTriangleProcess 3 3 ω' 1) | caFiltration 3 0] ω) =ᵐ[μ]
      fun _ ↦ (8 / 3 : ℝ) := by
    have hdecomp : μ[(fun ω ↦ totalTriangleProcess 3 ω 1) | caFiltration 3 0] =ᵐ[μ]
        fun ω ↦ (1 / 3 : ℝ) *
            (∑ i : Fin 3, μ[(fun ω' ↦ nodeTriangleProcess 3 i.1 ω' 1) | caFiltration 3 0] ω) +
          (1 / 3 : ℝ) *
            μ[(fun ω' ↦ nodeTriangleProcess 3 3 ω' 1) | caFiltration 3 0] ω := by
      rw [hμ]
      exact condExp_totalTriangleProcess_succ G₀ α ε hε 0
    filter_upwards [hdecomp, hce_tot, hce_new] with ω hd h2 h1
    rw [h2, h1] at hd
    linarith
  refine ⟨hce_tot, hprinted, ?_⟩
  filter_upwards [hce_tot, hprinted] with ω h2 h83
  rw [h2, h83]
  norm_num

/-- Counterexample to omitting the factor $\frac{1}{3}$ on the new-node conditional expectation
term in the decomposition of $E[\Delta_{s+1} \mid \mathcal{F}_s]$: on $G_0 = K_3$
(`⊤ : SimpleGraph (Fin 3)`), which satisfies all standing domain hypotheses for any
$\alpha \in \mathbb{R}$ and $\epsilon \ge 0$, at $s = 0$ the true conditional expectation
$E[\Delta_1 \mid \mathcal{F}_0]$ equals $2$ almost surely, whereas the formula without the factor
$\frac{1}{3}$ on $E[\Delta_{3, 1} \mid \mathcal{F}_0]$ equals $\frac{8}{3}$ almost surely. -/
theorem appendixA6_omitted_third_counterexample {α ε : ℝ} (hε : 0 ≤ ε) :
    let G₀ : CAGraphState 3 0 := (⊤ : SimpleGraph (Fin 3))
    let μ := caTrajMeasure G₀ α ε hε
    (μ[(fun ω ↦ totalTriangleProcess 3 ω 1) | caFiltration 3 0] =ᵐ[μ] fun _ ↦ (2 : ℝ)) ∧
    ((fun ω ↦ (1 / 3 : ℝ) *
        (∑ i : Fin 3, μ[(fun ω' ↦ nodeTriangleProcess 3 i.1 ω' 1) | caFiltration 3 0] ω) +
        μ[(fun ω' ↦ nodeTriangleProcess 3 3 ω' 1) | caFiltration 3 0] ω) =ᵐ[μ]
      fun _ ↦ (8 / 3 : ℝ)) ∧
    (∀ᵐ ω ∂μ, μ[(fun ω' ↦ totalTriangleProcess 3 ω' 1) | caFiltration 3 0] ω ≠
      (1 / 3 : ℝ) *
        (∑ i : Fin 3, μ[(fun ω' ↦ nodeTriangleProcess 3 i.1 ω' 1) | caFiltration 3 0] ω) +
        μ[(fun ω' ↦ nodeTriangleProcess 3 3 ω' 1) | caFiltration 3 0] ω) := by
  intro G₀ μ
  exact appendixA6_omitted_third_counterexample_aux hε G₀ rfl μ rfl

/-- **Joint Intended-Domain Non-Vacuity Witness**:
For $G'_0 = K_3$ (`Fin 3`) and $G''_0 = K_{12}$ (`Fin 12`), and both parameter pairs
$(\alpha, \epsilon) = (1, 0)$ and $(\alpha, \epsilon) = (1, 1)$, all standing domain
hypotheses hold and `prop2_nodeDegree_submartingale`, `prop3_nodeTriangle_submartingale`,
and `cor3_2_totalTriangle_submartingale` hold simultaneously for every node `i : ℕ`. -/
theorem caSubmartingale_intendedDomain_witness :
    let G₃ : CAGraphState 3 0 := (⊤ : SimpleGraph (Fin 3))
    let G₁₂ : CAGraphState 12 0 := (⊤ : SimpleGraph (Fin 12))
    ((0 < (0 : ℝ) ∧ 2 ≤ 3) ∨ ((0 : ℝ) = 0 ∧ 2 ≤ (activeClusteringVertices G₃).card)) ∧
    ((0 < (1 : ℝ) ∧ 2 ≤ 3) ∨ ((1 : ℝ) = 0 ∧ 2 ≤ (activeClusteringVertices G₃).card)) ∧
    ((0 < (0 : ℝ) ∧ 2 ≤ 12) ∨ ((0 : ℝ) = 0 ∧ 2 ≤ (activeClusteringVertices G₁₂).card)) ∧
    ((0 < (1 : ℝ) ∧ 2 ≤ 12) ∨ ((1 : ℝ) = 0 ∧ 2 ≤ (activeClusteringVertices G₁₂).card)) ∧
    (∀ i : ℕ,
      Submartingale (fun s ω ↦ nodeDegreeProcess 3 i ω s) (caFiltration 3)
        (caTrajMeasure G₃ 1 0 le_rfl) ∧
      Submartingale (fun s ω ↦ nodeTriangleProcess 3 i ω s) (caFiltration 3)
        (caTrajMeasure G₃ 1 0 le_rfl) ∧
      Submartingale (fun s ω ↦ nodeDegreeProcess 3 i ω s) (caFiltration 3)
        (caTrajMeasure G₃ 1 1 zero_le_one) ∧
      Submartingale (fun s ω ↦ nodeTriangleProcess 3 i ω s) (caFiltration 3)
        (caTrajMeasure G₃ 1 1 zero_le_one) ∧
      Submartingale (fun s ω ↦ nodeDegreeProcess 12 i ω s) (caFiltration 12)
        (caTrajMeasure G₁₂ 1 0 le_rfl) ∧
      Submartingale (fun s ω ↦ nodeTriangleProcess 12 i ω s) (caFiltration 12)
        (caTrajMeasure G₁₂ 1 0 le_rfl) ∧
      Submartingale (fun s ω ↦ nodeDegreeProcess 12 i ω s) (caFiltration 12)
        (caTrajMeasure G₁₂ 1 1 zero_le_one) ∧
      Submartingale (fun s ω ↦ nodeTriangleProcess 12 i ω s) (caFiltration 12)
        (caTrajMeasure G₁₂ 1 1 zero_le_one)) ∧
    Submartingale (fun s ω ↦ totalTriangleProcess 3 ω s) (caFiltration 3)
      (caTrajMeasure G₃ 1 0 le_rfl) ∧
    Submartingale (fun s ω ↦ totalTriangleProcess 3 ω s) (caFiltration 3)
      (caTrajMeasure G₃ 1 1 zero_le_one) ∧
    Submartingale (fun s ω ↦ totalTriangleProcess 12 ω s) (caFiltration 12)
      (caTrajMeasure G₁₂ 1 0 le_rfl) ∧
    Submartingale (fun s ω ↦ totalTriangleProcess 12 ω s) (caFiltration 12)
      (caTrajMeasure G₁₂ 1 1 zero_le_one) := by
  intro G₃ G₁₂
  have hdom₃₀ := completeGraph_domain_holds 3 le_rfl le_rfl
  have hdom₃₁ := completeGraph_domain_holds 3 le_rfl zero_le_one
  have hdom₁₂₀ := completeGraph_domain_holds 12 (by omega) le_rfl
  have hdom₁₂₁ := completeGraph_domain_holds 12 (by omega) zero_le_one
  refine ⟨hdom₃₀, hdom₃₁, hdom₁₂₀, hdom₁₂₁, fun i ↦ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_⟩
  · exact prop2_nodeDegree_submartingale G₃ zero_le_one le_rfl hdom₃₀ i
  · exact prop3_nodeTriangle_submartingale G₃ zero_le_one le_rfl hdom₃₀ i
  · exact prop2_nodeDegree_submartingale G₃ zero_le_one zero_le_one hdom₃₁ i
  · exact prop3_nodeTriangle_submartingale G₃ zero_le_one zero_le_one hdom₃₁ i
  · exact prop2_nodeDegree_submartingale G₁₂ zero_le_one le_rfl hdom₁₂₀ i
  · exact prop3_nodeTriangle_submartingale G₁₂ zero_le_one le_rfl hdom₁₂₀ i
  · exact prop2_nodeDegree_submartingale G₁₂ zero_le_one zero_le_one hdom₁₂₁ i
  · exact prop3_nodeTriangle_submartingale G₁₂ zero_le_one zero_le_one hdom₁₂₁ i
  · exact cor3_2_totalTriangle_submartingale G₃ zero_le_one le_rfl hdom₃₀
  · exact cor3_2_totalTriangle_submartingale G₃ zero_le_one zero_le_one hdom₃₁
  · exact cor3_2_totalTriangle_submartingale G₁₂ zero_le_one le_rfl hdom₁₂₀
  · exact cor3_2_totalTriangle_submartingale G₁₂ zero_le_one zero_le_one hdom₁₂₁

end ErratumAndIntendedDomainWitness

end Papers.arxiv_2403_00551
