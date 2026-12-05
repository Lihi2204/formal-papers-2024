module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Shapiro, Yan Li,
   "Distributionally robust stochastic optimal control", arXiv:2406.05648,
   https://arxiv.org/abs/2406.05648. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Constructions.BergeMaximum
public import PaperLib.Optimization.GameTheory.ZeroSum
public import PaperLib.Optimization.Minimax.SionMinimax
public import PaperLib.Topology.FixedPoint.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable

import PaperLib.Topology.FixedPoint.FanGlicksberg
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.Sequences

/-!
# Set-Valued Continuity, Parametric Integrals, and Probability-Measure Minimax Theory

Multifunction continuity, measurable approximate maximizer selection, parametric probability-measure
integration continuity, and measure-theoretic saddle-point duality for distributionally robust
stochastic optimal control (`arXiv:2406.05648`), formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2406_05648.IsSeqClosedMultifunction`,
  `Papers.arxiv_2406_05648.IsClosedGraphMultifunction`,
  `Papers.arxiv_2406_05648.isClosedGraphMultifunction_iff_seq`,
  `Papers.arxiv_2406_05648.IsClosedGraphMultifunction.isClosed_apply`,
  `Papers.arxiv_2406_05648.isClosedGraphMultifunction_iff_isClosed_and_upperHemicontinuous`:
  sequential closedness, closed graphs, and equivalence with closed fibers plus upper
  hemicontinuity on compact Hausdorff targets.
- `Papers.arxiv_2406_05648.IsContinuousMultifunction`,
  `Papers.arxiv_2406_05648.IsLiteralAppendixLSC`,
  `Papers.arxiv_2406_05648.isLiteralAppendixLSC_of_upperHemicontinuous`,
  `Papers.arxiv_2406_05648.exists_counterexample_literalAppendixLSC_berge`:
  continuous multifunctions and counterexample showing that quantifying over whole-fiber
  neighborhoods breaks Berge's maximum theorem.
- `Papers.arxiv_2406_05648.IsContinuousMultifunction.isContinuousCorrespondence`,
  `Papers.arxiv_2406_05648.continuous_paramSupVal_of_isContinuousMultifunction`,
  `Papers.arxiv_2406_05648.continuous_paramInfVal_of_isContinuousMultifunction`,
  `Papers.arxiv_2406_05648.continuous_paramSupVal_compact`,
  `Papers.arxiv_2406_05648.continuous_sInf_univ_of_continuous`,
  `Papers.arxiv_2406_05648.continuous_sSup_univ_of_continuous`,
  `Papers.arxiv_2406_05648.isContinuousMultifunction_const`,
  `Papers.arxiv_2406_05648.sSup_image_closure_eq`,
  `Papers.arxiv_2406_05648.continuous_sSup_const_of_nonempty`,
  `Papers.arxiv_2406_05648.isContinuousMultifunction_of_discreteTopology`:
  Berge's maximum theorem via `MeasureTheory.continuous_correspondenceSup` and specializations.
- `Papers.arxiv_2406_05648.measurable_sSup_of_caratheodory`,
  `Papers.arxiv_2406_05648.exists_measurable_eps_argmax_of_caratheodory`:
  Carathéodory supremum measurability and measurable $\varepsilon$-argmax selection via
  `MeasureTheory.exists_castaing_seq`.
- `Papers.arxiv_2406_05648.compactSpace_probabilityMeasure`,
  `Papers.arxiv_2406_05648.metrizableSpace_probabilityMeasure`,
  `Papers.arxiv_2406_05648.polishSpace_probabilityMeasure`,
  `Papers.arxiv_2406_05648.borelSpace_probabilityMeasure`,
  `tendsto_integral_of_tendsto_continuousMap_of_tendsto_probabilityMeasure`,
  `Papers.arxiv_2406_05648.continuous_integral_parametric`,
  `Papers.arxiv_2406_05648.continuous_prod_integral_parametric`:
  weak-$*$ compactness, metrizability, Polish/Borel structure, and joint continuity of parametric
  integrals.
- `Papers.arxiv_2406_05648.isSaddlePointOn_iff_opt_and_minimax_eq_maximin`,
  `Papers.arxiv_2406_05648.minimaxValue_eq_maximinValue_of_isSaddlePointOn`,
  `Papers.arxiv_2406_05648.minimaxValue_eq_maximinValue_sion`,
  `Papers.arxiv_2406_05648.iInf_iSup_eq_iSup_iInf_sion`,
  `Papers.arxiv_2406_05648.exists_saddlePoint_randomized_measure`,
  `Papers.arxiv_2406_05648.exists_saddlePoint_convex_pure_measure`:
  saddle-point optimality characterization, Sion minimax wrapper, and saddle-point existence for
  randomized and convex pure actions against weakly closed convex ambiguity sets.

## Source correspondence

- `\label{rem-conv}`: `compactSpace_probabilityMeasure`, `metrizableSpace_probabilityMeasure`,
  `polishSpace_probabilityMeasure`, `borelSpace_probabilityMeasure`,
  `tendsto_integral_of_tendsto_continuousMap_of_tendsto_probabilityMeasure`,
  `continuous_integral_parametric`, `continuous_prod_integral_parametric`.
- `\label{rem-saddle}`, `\eqref{minmax-1}`, `\eqref{minmax-2}`:
  `isSaddlePointOn_iff_opt_and_minimax_eq_maximin`,
  `minimaxValue_eq_maximinValue_of_isSaddlePointOn`, `minimaxValue_eq_maximinValue_sion`,
  `iInf_iSup_eq_iSup_iInf_sion`, `exists_saddlePoint_randomized_measure`,
  `exists_saddlePoint_convex_pure_measure`.
- `\label{sec-appen}`, `\eqref{valfun}`, `\label{th-app}`: `IsSeqClosedMultifunction`,
  `IsClosedGraphMultifunction`, `isClosedGraphMultifunction_iff_seq`,
  `IsClosedGraphMultifunction.isClosed_apply`,
  `isClosedGraphMultifunction_iff_isClosed_and_upperHemicontinuous`, `IsContinuousMultifunction`,
  `IsLiteralAppendixLSC`, `isLiteralAppendixLSC_of_upperHemicontinuous`,
  `exists_counterexample_literalAppendixLSC_berge`,
  `IsContinuousMultifunction.isContinuousCorrespondence`,
  `continuous_paramSupVal_of_isContinuousMultifunction`,
  `continuous_paramInfVal_of_isContinuousMultifunction`, `continuous_paramSupVal_compact`,
  `continuous_sInf_univ_of_continuous`, `continuous_sSup_univ_of_continuous`,
  `isContinuousMultifunction_const`, `sSup_image_closure_eq`, `continuous_sSup_const_of_nonempty`,
  `isContinuousMultifunction_of_discreteTopology`, `measurable_sSup_of_caratheodory`,
  `exists_measurable_eps_argmax_of_caratheodory`.

## Formalization Notes

- In the Appendix, the prose definition of lower semicontinuity quantifies
  over neighborhoods $\mathcal{V}$ of the entire fiber $\Phi(\bar{\gamma})$ rather than open sets
  $\mathcal{V}$ meeting $\Phi(\bar{\gamma})$, and omits nonemptiness of $\Phi(\gamma)$. Under that
  literal wording (`IsLiteralAppendixLSC`), every upper hemicontinuous multifunction with nonempty
  values automatically satisfies the condition (`isLiteralAppendixLSC_of_upperHemicontinuous`), so a
  closed-graph multifunction need not have a continuous supremum value function
  (`exists_counterexample_literalAppendixLSC_berge`). Using standard lower hemicontinuity
  (`LowerHemicontinuous`) together with nonempty values (`IsContinuousMultifunction`) restores
  continuity of the parametric value function (`continuous_paramSupVal_compact`).
-/

@[expose] public section

namespace Papers.arxiv_2406_05648

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped BoundedContinuousFunction NNReal ENNReal

/-! ### Multifunction Continuity, Closed Graphs, and Berge's Maximum Theorem -/

section MultifunctionContinuity

/-- Sequential closedness of a multifunction $\Phi : \Gamma \to \mathcal{P}(X)$: whenever
$\gamma_n \to \gamma$, $x_n \in \Phi(\gamma_n)$ for all $n$, and $x_n \to x$, we have
$x \in \Phi(\gamma)$. -/
def IsSeqClosedMultifunction {Γ X : Type*} [TopologicalSpace Γ] [TopologicalSpace X]
    (Φ : Γ → Set X) : Prop :=
  ∀ (γSeq : ℕ → Γ) (γ : Γ) (xSeq : ℕ → X) (x : X),
    Tendsto γSeq atTop (𝓝 γ) → (∀ n, xSeq n ∈ Φ (γSeq n)) → Tendsto xSeq atTop (𝓝 x) → x ∈ Φ γ

/-- Definitional unfolding of `IsSeqClosedMultifunction`. -/
lemma isSeqClosedMultifunction_def {Γ X : Type*} [TopologicalSpace Γ] [TopologicalSpace X]
    (Φ : Γ → Set X) :
    IsSeqClosedMultifunction Φ =
      ∀ (γSeq : ℕ → Γ) (γ : Γ) (xSeq : ℕ → X) (x : X),
        Tendsto γSeq atTop (𝓝 γ) → (∀ n, xSeq n ∈ Φ (γSeq n)) → Tendsto xSeq atTop (𝓝 x) →
          x ∈ Φ γ := rfl

/-- Characterization of `IsSeqClosedMultifunction`. -/
@[simp, grind =]
lemma isSeqClosedMultifunction_iff {Γ X : Type*} [TopologicalSpace Γ] [TopologicalSpace X]
    {Φ : Γ → Set X} :
    IsSeqClosedMultifunction Φ ↔
      ∀ (γSeq : ℕ → Γ) (γ : Γ) (xSeq : ℕ → X) (x : X),
        Tendsto γSeq atTop (𝓝 γ) → (∀ n, xSeq n ∈ Φ (γSeq n)) → Tendsto xSeq atTop (𝓝 x) →
          x ∈ Φ γ := Iff.rfl

/-- Closed-graph property of a multifunction $\Phi : \Gamma \to \mathcal{P}(X)$: the graph
$\{(\gamma, x) \in \Gamma \times X \mid x \in \Phi(\gamma)\}$ is closed in the product topology. -/
def IsClosedGraphMultifunction {Γ X : Type*} [TopologicalSpace Γ] [TopologicalSpace X]
    (Φ : Γ → Set X) : Prop :=
  IsClosed {p : Γ × X | p.2 ∈ Φ p.1}

/-- Definitional unfolding of `IsClosedGraphMultifunction`. -/
lemma isClosedGraphMultifunction_def {Γ X : Type*} [TopologicalSpace Γ] [TopologicalSpace X]
    (Φ : Γ → Set X) :
    IsClosedGraphMultifunction Φ = IsClosed {p : Γ × X | p.2 ∈ Φ p.1} := rfl

/-- Characterization of `IsClosedGraphMultifunction`. -/
@[simp, grind =]
lemma isClosedGraphMultifunction_iff {Γ X : Type*} [TopologicalSpace Γ] [TopologicalSpace X]
    {Φ : Γ → Set X} :
    IsClosedGraphMultifunction Φ ↔ IsClosed {p : Γ × X | p.2 ∈ Φ p.1} := Iff.rfl

/-- Every closed-graph multifunction is sequentially closed. -/
lemma IsClosedGraphMultifunction.isSeqClosed {Γ X : Type*} [TopologicalSpace Γ]
    [TopologicalSpace X] {Φ : Γ → Set X} (hΦ : IsClosedGraphMultifunction Φ) :
    IsSeqClosedMultifunction Φ := fun _ _ _ _ hγ hmem hx ↦
  hΦ.mem_of_tendsto (hγ.prodMk_nhds hx) (Eventually.of_forall hmem)

/-- On first-countable parameter and target spaces, closedness of the graph of $\Phi$ is equivalent
to sequential closedness. -/
theorem isClosedGraphMultifunction_iff_seq {Γ X : Type*} [TopologicalSpace Γ]
    [TopologicalSpace X] [FirstCountableTopology Γ] [FirstCountableTopology X] {Φ : Γ → Set X} :
    IsClosedGraphMultifunction Φ ↔ IsSeqClosedMultifunction Φ := by
  refine ⟨IsClosedGraphMultifunction.isSeqClosed, fun hseq ↦ ?_⟩
  rw [isClosedGraphMultifunction_iff, ← isSeqClosed_iff_isClosed]
  intro pSeq p hmem hp
  exact hseq (fun n ↦ (pSeq n).1) p.1 (fun n ↦ (pSeq n).2) p.2
    (continuous_fst.continuousAt.tendsto.comp hp) hmem
    (continuous_snd.continuousAt.tendsto.comp hp)

/-- Every closed-graph multifunction is closed-valued: $\Phi(\gamma)$ is closed for every
$\gamma \in \Gamma$. -/
theorem IsClosedGraphMultifunction.isClosed_apply {Γ X : Type*} [TopologicalSpace Γ]
    [TopologicalSpace X] {Φ : Γ → Set X} (hΦ : IsClosedGraphMultifunction Φ) (γ : Γ) :
    IsClosed (Φ γ) :=
  hΦ.preimage (continuous_const.prodMk continuous_id)

/-- On a compact Hausdorff target space $X$, a multifunction $\Phi : \Gamma \to \mathcal{P}(X)$ has
a closed graph if and only if $\Phi$ is closed-valued and upper hemicontinuous. -/
theorem isClosedGraphMultifunction_iff_isClosed_and_upperHemicontinuous {Γ X : Type*}
    [TopologicalSpace Γ] [TopologicalSpace X] [CompactSpace X] [T2Space X] {Φ : Γ → Set X} :
    IsClosedGraphMultifunction Φ ↔ (∀ γ, IsClosed (Φ γ)) ∧ UpperHemicontinuous Φ := by
  let UΓ : Set Γ := Set.univ
  let UX : Set X := Set.univ
  constructor
  · intro hΦ
    refine ⟨hΦ.isClosed_apply, ?_⟩
    rw [← upperHemicontinuousOn_univ_iff]
    let e : UΓ × UX ≃ₜ Γ × X := (Homeomorph.Set.univ Γ).prodCongr (Homeomorph.Set.univ X)
    have hsub : IsClosed {p : UΓ × UX | (p.2 : X) ∈ Φ (p.1 : Γ)} := hΦ.preimage e.continuous
    exact upperHemicontinuousOn_of_isClosed_subspace_graph isCompact_univ
      (fun _ _ ↦ subset_univ _) hsub
  · rintro ⟨hcl, huhc⟩
    let e : Γ × X ≃ₜ UΓ × UX := ((Homeomorph.Set.univ Γ).prodCongr (Homeomorph.Set.univ X)).symm
    have hsub : IsClosed {p : UΓ × UX | (p.2 : X) ∈ Φ (p.1 : Γ)} :=
      isClosed_subspace_graph_of_upperHemicontinuousOn_of_isCompact
        (huhc.upperHemicontinuousOn UΓ) (fun γ _ ↦ (hcl γ).isCompact)
    exact hsub.preimage e.continuous

/-- Continuity of a multifunction $\Phi : \Gamma \to \mathcal{P}(X)$: $\Phi$ has nonempty values,
a closed graph, and is lower hemicontinuous. -/
def IsContinuousMultifunction {Γ X : Type*} [TopologicalSpace Γ] [TopologicalSpace X]
    (Φ : Γ → Set X) : Prop :=
  (∀ γ, (Φ γ).Nonempty) ∧ IsClosedGraphMultifunction Φ ∧ LowerHemicontinuous Φ

/-- Definitional unfolding of `IsContinuousMultifunction`. -/
lemma isContinuousMultifunction_def {Γ X : Type*} [TopologicalSpace Γ] [TopologicalSpace X]
    (Φ : Γ → Set X) :
    IsContinuousMultifunction Φ =
      ((∀ γ, (Φ γ).Nonempty) ∧ IsClosedGraphMultifunction Φ ∧ LowerHemicontinuous Φ) := rfl

/-- Characterization of `IsContinuousMultifunction`. -/
@[simp, grind =]
lemma isContinuousMultifunction_iff {Γ X : Type*} [TopologicalSpace Γ] [TopologicalSpace X]
    {Φ : Γ → Set X} :
    IsContinuousMultifunction Φ ↔
      (∀ γ, (Φ γ).Nonempty) ∧ IsClosedGraphMultifunction Φ ∧ LowerHemicontinuous Φ := Iff.rfl

/-- Nonempty-fiber projection for `IsContinuousMultifunction`. -/
lemma IsContinuousMultifunction.nonempty {Γ X : Type*} [TopologicalSpace Γ] [TopologicalSpace X]
    {Φ : Γ → Set X} (hΦ : IsContinuousMultifunction Φ) (γ : Γ) : (Φ γ).Nonempty := hΦ.1 γ

/-- Closed-graph projection for `IsContinuousMultifunction`. -/
lemma IsContinuousMultifunction.isClosedGraph {Γ X : Type*} [TopologicalSpace Γ]
    [TopologicalSpace X] {Φ : Γ → Set X} (hΦ : IsContinuousMultifunction Φ) :
    IsClosedGraphMultifunction Φ := hΦ.2.1

/-- Lower-hemicontinuity projection for `IsContinuousMultifunction`. -/
lemma IsContinuousMultifunction.lowerHemicontinuous {Γ X : Type*} [TopologicalSpace Γ]
    [TopologicalSpace X] {Φ : Γ → Set X} (hΦ : IsContinuousMultifunction Φ) :
    LowerHemicontinuous Φ := hΦ.2.2

/-- Closed-fiber projection for `IsContinuousMultifunction`. -/
lemma IsContinuousMultifunction.isClosed_apply {Γ X : Type*} [TopologicalSpace Γ]
    [TopologicalSpace X] {Φ : Γ → Set X} (hΦ : IsContinuousMultifunction Φ) (γ : Γ) :
    IsClosed (Φ γ) := hΦ.isClosedGraph.isClosed_apply γ

/-- Compact-fiber projection for `IsContinuousMultifunction` into a compact target space. -/
lemma IsContinuousMultifunction.isCompact_apply {Γ X : Type*} [TopologicalSpace Γ]
    [TopologicalSpace X] [CompactSpace X] {Φ : Γ → Set X} (hΦ : IsContinuousMultifunction Φ)
    (γ : Γ) : IsCompact (Φ γ) := (hΦ.isClosed_apply γ).isCompact

/-- Upper-hemicontinuity projection for `IsContinuousMultifunction` into a compact Hausdorff
target space. -/
lemma IsContinuousMultifunction.upperHemicontinuous {Γ X : Type*} [TopologicalSpace Γ]
    [TopologicalSpace X] [CompactSpace X] [T2Space X] {Φ : Γ → Set X}
    (hΦ : IsContinuousMultifunction Φ) : UpperHemicontinuous Φ :=
  (isClosedGraphMultifunction_iff_isClosed_and_upperHemicontinuous.mp hΦ.isClosedGraph).2

/-- Literal whole-fiber neighborhood condition written in the prose definition of lower
semicontinuity: for every $\gamma_0 \in \Gamma$ and every neighborhood $V$ of the entire set
$\Phi(\gamma_0)$, there exists a neighborhood $U$ of $\gamma_0$ such that $V \cap \Phi(\gamma)$ is
nonempty for all $\gamma \in U$. -/
def IsLiteralAppendixLSC {Γ X : Type*} [TopologicalSpace Γ] [TopologicalSpace X]
    (Φ : Γ → Set X) : Prop :=
  ∀ γ₀ : Γ, ∀ V ∈ 𝓝ˢ (Φ γ₀), ∃ U ∈ 𝓝 γ₀, ∀ γ ∈ U, (V ∩ Φ γ).Nonempty

/-- Definitional unfolding of `IsLiteralAppendixLSC`. -/
lemma isLiteralAppendixLSC_def {Γ X : Type*} [TopologicalSpace Γ] [TopologicalSpace X]
    (Φ : Γ → Set X) :
    IsLiteralAppendixLSC Φ =
      ∀ γ₀ : Γ, ∀ V ∈ 𝓝ˢ (Φ γ₀), ∃ U ∈ 𝓝 γ₀, ∀ γ ∈ U, (V ∩ Φ γ).Nonempty := rfl

/-- Characterization of `IsLiteralAppendixLSC`. -/
@[simp, grind =]
lemma isLiteralAppendixLSC_iff {Γ X : Type*} [TopologicalSpace Γ] [TopologicalSpace X]
    {Φ : Γ → Set X} :
    IsLiteralAppendixLSC Φ ↔
      ∀ γ₀ : Γ, ∀ V ∈ 𝓝ˢ (Φ γ₀), ∃ U ∈ 𝓝 γ₀, ∀ γ ∈ U, (V ∩ Φ γ).Nonempty := Iff.rfl

/-- Every upper hemicontinuous multifunction with nonempty values automatically satisfies
`IsLiteralAppendixLSC`, since $\Phi(\gamma) \subseteq V$ and $\Phi(\gamma) \ne \emptyset$ imply
$V \cap \Phi(\gamma) \ne \emptyset$. -/
theorem isLiteralAppendixLSC_of_upperHemicontinuous {Γ X : Type*} [TopologicalSpace Γ]
    [TopologicalSpace X] {Φ : Γ → Set X} (hne : ∀ γ, (Φ γ).Nonempty)
    (huhc : UpperHemicontinuous Φ) : IsLiteralAppendixLSC Φ := by
  intro γ₀ V hV
  refine ⟨{γ | Φ γ ⊆ V}, (upperHemicontinuous_iff_preimage_Iic.mp huhc) γ₀ V hV, fun γ hγ ↦ ?_⟩
  obtain ⟨x, hx⟩ := hne γ
  exact ⟨x, hγ hx, hx⟩

/-- Counterexample on $[0, 1]$ showing that replacing genuine lower hemicontinuity by
`IsLiteralAppendixLSC` breaks continuity of the parametric supremum value function even for
nonempty, closed-graph, convex-valued multifunctions and linear continuous objectives. -/
theorem exists_counterexample_literalAppendixLSC_berge :
    let X := Set.Icc (0 : ℝ) 1
    let z₀ : X := ⟨0, le_rfl, zero_le_one⟩
    let Φ : X → Set X := fun γ ↦ if (γ : ℝ) = 0 then Set.univ else {z₀}
    let f : X × X → ℝ := fun p ↦ (p.1 : ℝ)
    IsSeqClosedMultifunction Φ ∧ IsClosedGraphMultifunction Φ ∧ IsLiteralAppendixLSC Φ ∧
      (∀ γ, (Φ γ).Nonempty) ∧ (∀ γ, Convex ℝ (Subtype.val '' Φ γ)) ∧
      ¬ Continuous (fun γ ↦ sSup ((fun x ↦ f (x, γ)) '' Φ γ)) := by
  let X := Set.Icc (0 : ℝ) 1
  let z₀ : X := ⟨0, le_rfl, zero_le_one⟩
  let z₁ : X := ⟨1, zero_le_one, le_rfl⟩
  let Φ : X → Set X := fun γ ↦ if (γ : ℝ) = 0 then Set.univ else {z₀}
  let f : X × X → ℝ := fun p ↦ (p.1 : ℝ)
  have hcg : IsClosedGraphMultifunction Φ := by
    rw [isClosedGraphMultifunction_iff]
    have heq : {p : X × X | p.2 ∈ Φ p.1} =
        {p : X × X | (p.1 : ℝ) = 0} ∪ {p : X × X | p.2 = z₀} := by
      ext ⟨γ, x⟩
      by_cases hγ : (γ : ℝ) = 0
      · have hγz : γ = z₀ := Subtype.ext hγ
        simp only [Φ, hγ, ↓reduceIte, mem_ofPred_eq, mem_univ, mem_union, true_or]
      · simp only [Φ, hγ, ↓reduceIte, mem_ofPred_eq, mem_singleton_iff, mem_union, false_or]
    rw [heq]
    exact (isClosed_eq (continuous_subtype_val.comp continuous_fst) continuous_const).union
      (isClosed_eq continuous_snd continuous_const)
  have hne (γ : X) : (Φ γ).Nonempty := by
    by_cases hγ : (γ : ℝ) = 0
    · simp only [Φ, hγ, ↓reduceIte]; exact ⟨z₀, trivial⟩
    · simp only [Φ, hγ, ↓reduceIte]; exact singleton_nonempty z₀
  have huhc : UpperHemicontinuous Φ :=
    (isClosedGraphMultifunction_iff_isClosed_and_upperHemicontinuous.mp hcg).2
  have hlsc_lit : IsLiteralAppendixLSC Φ := isLiteralAppendixLSC_of_upperHemicontinuous hne huhc
  have hconv (γ : X) : Convex ℝ (Subtype.val '' Φ γ) := by
    by_cases hγ : (γ : ℝ) = 0
    · simp only [Φ, hγ, ↓reduceIte, image_univ, Subtype.range_coe_subtype]
      exact convex_Icc 0 1
    · simp only [Φ, hγ, ↓reduceIte, image_singleton]
      exact convex_singleton _
  have hval_zero : sSup ((fun x ↦ f (x, z₀)) '' Φ z₀) = 1 := by
    have hΦ0 : Φ z₀ = Set.univ := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    rw [hΦ0]
    refine le_antisymm (csSup_le ⟨0, z₀, trivial, rfl⟩ ?_) (le_csSup ⟨1, ?_⟩ ⟨z₁, trivial, rfl⟩)
    · rintro _ ⟨x, -, rfl⟩; exact x.2.2
    · rintro _ ⟨x, -, rfl⟩; exact x.2.2
  have hval_pos (γ : X) (hγ : (γ : ℝ) ≠ 0) : sSup ((fun x ↦ f (x, γ)) '' Φ γ) = 0 := by
    have hΦγ : Φ γ = {z₀} := ite_eq_right_iff.mpr fun h ↦ absurd h hγ
    rw [hΦγ, image_singleton, csSup_singleton]
  have hnot_cont : ¬ Continuous (fun γ ↦ sSup ((fun x ↦ f (x, γ)) '' Φ γ)) := by
    intro hcont
    let γSeq : ℕ → X := fun n ↦
      ⟨1 / ((n : ℝ) + 1), by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
    have hγ_tendsto : Tendsto γSeq atTop (𝓝 z₀) := by
      rw [tendsto_subtype_rng]
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    have hv_tendsto : Tendsto (fun n ↦ sSup ((fun x ↦ f (x, γSeq n)) '' Φ (γSeq n))) atTop
        (𝓝 (sSup ((fun x ↦ f (x, z₀)) '' Φ z₀))) :=
      (hcont.tendsto z₀).comp hγ_tendsto
    have hv_eq_zero :
        (fun n ↦ sSup ((fun x ↦ f (x, γSeq n)) '' Φ (γSeq n))) = fun _ ↦ (0 : ℝ) := by
      ext n
      exact hval_pos (γSeq n) (by change (1 : ℝ) / ((n : ℝ) + 1) ≠ 0; positivity)
    rw [hv_eq_zero, hval_zero] at hv_tendsto
    exact absurd (tendsto_nhds_unique tendsto_const_nhds hv_tendsto) (by norm_num)
  exact ⟨hcg.isSeqClosed, hcg, hlsc_lit, hne, hconv, hnot_cont⟩

/-- Bridge from `IsContinuousMultifunction` on a compact Hausdorff target to
`MeasureTheory.IsContinuousCorrespondence`. -/
lemma IsContinuousMultifunction.isContinuousCorrespondence {Γ X : Type*} [TopologicalSpace Γ]
    [TopologicalSpace X] [CompactSpace X] [T2Space X] {Φ : Γ → Set X}
    (hΦ : IsContinuousMultifunction Φ) : MeasureTheory.IsContinuousCorrespondence Φ :=
  ⟨hΦ.nonempty, hΦ.isCompact_apply, hΦ.upperHemicontinuous, hΦ.lowerHemicontinuous⟩

/-- **Berge's maximum theorem** (supremum value continuity on general topological parameter
spaces): if $X$ is compact Hausdorff, $f : X \times \Gamma \to \mathbb{R}$ is continuous, and
$\Phi : \Gamma \to \mathcal{P}(X)$ is a continuous multifunction, then
$\gamma \mapsto \sup_{x \in \Phi(\gamma)} f(x, \gamma)$ is continuous on $\Gamma$. -/
theorem continuous_paramSupVal_of_isContinuousMultifunction {Γ X : Type*}
    [TopologicalSpace Γ] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {Φ : Γ → Set X} {f : X × Γ → ℝ} (hf : Continuous f) (hΦ : IsContinuousMultifunction Φ) :
    Continuous (fun γ ↦ sSup ((fun x ↦ f (x, γ)) '' Φ γ)) :=
  MeasureTheory.continuous_correspondenceSup hΦ.isContinuousCorrespondence
    (hf.comp continuous_swap)

/-- **Berge's maximum theorem** (infimum value continuity on general topological parameter spaces):
if $X$ is compact Hausdorff, $f : X \times \Gamma \to \mathbb{R}$ is continuous, and
$\Phi : \Gamma \to \mathcal{P}(X)$ is a continuous multifunction, then
$\gamma \mapsto \inf_{x \in \Phi(\gamma)} f(x, \gamma)$ is continuous on $\Gamma$. -/
theorem continuous_paramInfVal_of_isContinuousMultifunction {Γ X : Type*}
    [TopologicalSpace Γ] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {Φ : Γ → Set X} {f : X × Γ → ℝ} (hf : Continuous f) (hΦ : IsContinuousMultifunction Φ) :
    Continuous (fun γ ↦ sInf ((fun x ↦ f (x, γ)) '' Φ γ)) := by
  have heq : (fun γ ↦ sInf ((fun x ↦ f (x, γ)) '' Φ γ)) =
      fun γ ↦ -sSup ((fun x ↦ -f (x, γ)) '' Φ γ) := by
    ext γ
    rw [Real.sInf_def]; congr 2; ext y; simp only [Set.mem_neg, mem_image]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, by linarith⟩,
      fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, by linarith⟩⟩
  rw [heq]
  exact (continuous_paramSupVal_of_isContinuousMultifunction hf.neg hΦ).neg

/-- **Berge's maximum theorem on compact metric spaces**: if $X$ and $\Gamma$ are compact metric
spaces, $f : X \times \Gamma \to \mathbb{R}$ is continuous, and $\Phi : \Gamma \to \mathcal{P}(X)$
is a continuous multifunction, then $\gamma \mapsto \sup_{x \in \Phi(\gamma)} f(x, \gamma)$ is
continuous on $\Gamma$ with compact range in $\mathbb{R}$. -/
theorem continuous_paramSupVal_compact {Γ X : Type*}
    [MetricSpace Γ] [CompactSpace Γ] [MetricSpace X] [CompactSpace X]
    {Φ : Γ → Set X} {f : X × Γ → ℝ} (hf : Continuous f) (hΦ : IsContinuousMultifunction Φ) :
    Continuous (fun γ ↦ sSup ((fun x ↦ f (x, γ)) '' Φ γ)) ∧
      IsCompact (Set.range (fun γ ↦ sSup ((fun x ↦ f (x, γ)) '' Φ γ))) :=
  let hcont := continuous_paramSupVal_of_isContinuousMultifunction hf hΦ
  ⟨hcont, isCompact_range hcont⟩

/-- Unconstrained supremum continuity over a nonempty compact space $X$: if
$f : X \times \Gamma \to \mathbb{R}$ is continuous, then
$\gamma \mapsto \sup_{x \in X} f(x, \gamma)$ is continuous. -/
theorem continuous_sSup_univ_of_continuous {Γ X : Type*}
    [TopologicalSpace Γ] [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    {f : X × Γ → ℝ} (hf : Continuous f) :
    Continuous (fun γ ↦ sSup ((fun x ↦ f (x, γ)) '' Set.univ)) := by
  have huhc : UpperHemicontinuous (fun _ : Γ ↦ (Set.univ : Set X)) :=
    UpperHemicontinuous.of_forall_isOpen fun _ _ _ hsub ↦ Eventually.of_forall fun _ ↦ hsub
  have hlhc : LowerHemicontinuous (fun _ : Γ ↦ (Set.univ : Set X)) := by
    rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
    intro U _
    by_cases hU : U.Nonempty
    · convert isOpen_univ using 1; ext _; simp [hU]
    · convert isOpen_empty using 1; ext _; simp [not_nonempty_iff_eq_empty.mp hU]
  have hΦ : MeasureTheory.IsContinuousCorrespondence (fun _ : Γ ↦ (Set.univ : Set X)) :=
    ⟨fun _ ↦ univ_nonempty, fun _ ↦ isCompact_univ, huhc, hlhc⟩
  exact MeasureTheory.continuous_correspondenceSup hΦ (hf.comp continuous_swap)

/-- Unconstrained infimum continuity over a nonempty compact space $X$: if
$f : X \times \Gamma \to \mathbb{R}$ is continuous, then
$\gamma \mapsto \inf_{x \in X} f(x, \gamma)$ is continuous. -/
theorem continuous_sInf_univ_of_continuous {Γ X : Type*}
    [TopologicalSpace Γ] [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    {f : X × Γ → ℝ} (hf : Continuous f) :
    Continuous (fun γ ↦ sInf ((fun x ↦ f (x, γ)) '' Set.univ)) := by
  have heq : (fun γ ↦ sInf ((fun x ↦ f (x, γ)) '' Set.univ)) =
      fun γ ↦ -sSup ((fun x ↦ -f (x, γ)) '' Set.univ) := by
    ext γ
    rw [Real.sInf_def]; congr 2; ext y; simp only [Set.mem_neg, mem_image]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, by linarith⟩,
      fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, by linarith⟩⟩
  rw [heq]
  exact (continuous_sSup_univ_of_continuous hf.neg).neg

/-- A constant multifunction $\gamma \mapsto S$ with nonempty closed fiber $S \subseteq X$ is a
continuous multifunction. -/
theorem isContinuousMultifunction_const {Γ X : Type*} [TopologicalSpace Γ] [TopologicalSpace X]
    {S : Set X} (hne : S.Nonempty) (hcl : IsClosed S) :
    IsContinuousMultifunction (fun _ : Γ ↦ S) := by
  refine ⟨fun _ ↦ hne, hcl.preimage continuous_snd, ?_⟩
  rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
  intro U _
  by_cases hSU : (S ∩ U).Nonempty
  · convert isOpen_univ using 1; ext _; simp [hSU]
  · convert isOpen_empty using 1; ext _; simp [hSU]

/-- For any nonempty subset $S \subseteq X$ of a topological space and any continuous real-valued
function $g : X \to \mathbb{R}$ whose image on $\overline{S}$ is bounded above, taking the supremum
over $\overline{S}$ equals taking the supremum over $S$. -/
theorem sSup_image_closure_eq {X : Type*} [TopologicalSpace X] {S : Set X} {g : X → ℝ}
    (hne : S.Nonempty) (hg : Continuous g) (hbdd : BddAbove (g '' closure S)) :
    sSup (g '' closure S) = sSup (g '' S) := by
  have hbddS : BddAbove (g '' S) := hbdd.mono (image_mono subset_closure)
  refine le_antisymm ?_ (csSup_le_csSup hbdd (hne.image g) (image_mono subset_closure))
  refine csSup_le ((hne.mono subset_closure).image g) ?_
  rintro _ ⟨x, hxcl, rfl⟩
  exact closure_minimal (fun y hy ↦ le_csSup hbddS hy) isClosed_Iic
    (image_closure_subset_closure_image hg ⟨x, hxcl, rfl⟩)

/-- For any nonempty (not necessarily closed) subset $S \subseteq X$ of a compact space $X$ and any
jointly continuous function $f : X \times \Gamma \to \mathbb{R}$, the parametric supremum
$\gamma \mapsto \sup_{x \in S} f(x, \gamma)$ is continuous on $\Gamma$. -/
theorem continuous_sSup_const_of_nonempty {Γ X : Type*} [TopologicalSpace Γ]
    [TopologicalSpace X] [CompactSpace X] {S : Set X} {f : X × Γ → ℝ}
    (hne : S.Nonempty) (hf : Continuous f) :
    Continuous (fun γ ↦ sSup ((fun x ↦ f (x, γ)) '' S)) := by
  have heq : (fun γ ↦ sSup ((fun x ↦ f (x, γ)) '' S)) =
      fun γ ↦ sSup ((fun x : closure S ↦ f (x.1, γ)) '' Set.univ) := by
    ext γ
    have hg : Continuous (fun x : X ↦ f (x, γ)) := hf.comp (continuous_id.prodMk continuous_const)
    rw [← sSup_image_closure_eq hne hg (isClosed_closure.isCompact.image hg).bddAbove]
    congr 1; ext y; simp
  rw [heq]
  have : CompactSpace (closure S) := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  have : Nonempty (closure S) := (hne.mono subset_closure).to_subtype
  exact continuous_sSup_univ_of_continuous
    (hf.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))

/-- Every multifunction on a discrete parameter space $\Gamma$ with nonempty closed fibers is a
continuous multifunction. -/
theorem isContinuousMultifunction_of_discreteTopology {Γ X : Type*}
    [TopologicalSpace Γ] [DiscreteTopology Γ] [TopologicalSpace X]
    {Φ : Γ → Set X} (hne : ∀ γ, (Φ γ).Nonempty) (hcl : ∀ γ, IsClosed (Φ γ)) :
    IsContinuousMultifunction Φ := by
  refine ⟨hne, ?_, ?_⟩
  · rw [isClosedGraphMultifunction_iff, ← isOpen_compl_iff, isOpen_prod_iff]
    intro γ x hnot
    refine ⟨{γ}, (Φ γ)ᶜ, isOpen_discrete _, (hcl γ).isOpen_compl, rfl, hnot, ?_⟩
    rintro ⟨γ', x'⟩ ⟨hγ', hx'⟩
    have hγeq : γ' = γ := mem_singleton_iff.mp hγ'
    subst hγeq
    exact hx'
  · rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
    exact fun _ _ ↦ isOpen_discrete _

end MultifunctionContinuity

/-! ### Castaing Representation and Measurable $\varepsilon$-Maximizer Selection -/

section MeasurableSelection

private lemma measurable_caratheodory_uncurry {Z X : Type*} [MeasurableSpace Z]
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {g : Z → X → ℝ} (hg_meas : ∀ x, Measurable (fun z ↦ g z x))
    (hg_cont : ∀ z, Continuous (fun x ↦ g z x)) :
    Measurable (fun p : Z × X ↦ g p.1 p.2) := by
  classical
  let _ := upgradeIsCompletelyMetrizable X
  rcases isEmpty_or_nonempty X with hX | ⟨_⟩
  · exact measurable_of_empty _
  obtain ⟨dSeq, hd_dense⟩ := exists_dense_seq X
  have hex (n : ℕ) (x : X) : ∃ k, dist x (dSeq k) < 1 / ((n : ℝ) + 1) :=
    hd_dense.exists_dist_lt x (by positivity)
  let idx (n : ℕ) (x : X) : ℕ := Nat.find (hex n x)
  have hidx_meas (n : ℕ) : Measurable (idx n) :=
    measurable_find (hex n) fun k ↦ by
      have heq : {x : X | dist x (dSeq k) < 1 / ((n : ℝ) + 1)} =
          Metric.ball (dSeq k) (1 / ((n : ℝ) + 1)) := rfl
      rw [heq]
      exact Metric.isOpen_ball.measurableSet
  let approx (n : ℕ) (p : Z × X) : ℝ := g p.1 (dSeq (idx n p.2))
  have happrox_meas (n : ℕ) : Measurable (approx n) := by
    have heval : Measurable (fun q : Z × ℕ ↦ g q.1 (dSeq q.2)) :=
      measurable_from_prod_countable_left fun k ↦ hg_meas (dSeq k)
    exact heval.comp (measurable_fst.prodMk ((hidx_meas n).comp measurable_snd))
  have hlim (p : Z × X) : Tendsto (fun n ↦ approx n p) atTop (𝓝 (g p.1 p.2)) := by
    have hx_lim : Tendsto (fun n ↦ dSeq (idx n p.2)) atTop (𝓝 p.2) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_comm]
      have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (Nat.cast_add_one_pos N)
          (by exact_mod_cast Nat.add_le_add_right hn 1)
      exact (Nat.find_spec (hex n p.2)).trans (hle.trans_lt hN)
    exact ((hg_cont p.1).tendsto p.2).comp hx_lim
  exact measurable_of_tendsto_metrizable happrox_meas (tendsto_pi_nhds.mpr hlim)

/-- **Measurability of the Carathéodory supremum value function**: given an Effros-measurable
multifunction $\Phi : Z \to \mathcal{P}(X)$ with nonempty closed values in a compact Polish Borel
space $X$ and a Carathéodory function $g : Z \to X \to \mathbb{R}$, the value function
$z \mapsto \sup_{x \in \Phi(z)} g(z, x)$ is measurable. -/
theorem measurable_sSup_of_caratheodory {Z X : Type*} [MeasurableSpace Z]
    [TopologicalSpace X] [PolishSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {Φ : Z → Set X} {g : Z → X → ℝ}
    (hcl : ∀ z, IsClosed (Φ z)) (hne : ∀ z, (Φ z).Nonempty)
    (hmeas : MeasureTheory.IsEffrosMeasurable Φ)
    (hg_meas : ∀ x, Measurable (fun z ↦ g z x))
    (hg_cont : ∀ z, Continuous (fun x ↦ g z x)) :
    Measurable (fun z ↦ sSup (g z '' Φ z)) := by
  obtain ⟨seq, hseq_meas, hseq_mem, hseq_dense⟩ :=
    MeasureTheory.exists_castaing_seq hne hcl hmeas
  have hjoint : Measurable (fun p : Z × X ↦ g p.1 p.2) :=
    measurable_caratheodory_uncurry hg_meas hg_cont
  have hterm_meas (m : ℕ) : Measurable (fun z ↦ g z (seq m z)) :=
    hjoint.comp (measurable_id.prodMk (hseq_meas m))
  refine measurable_of_Ioi fun a ↦ ?_
  have heq : (fun z ↦ sSup (g z '' Φ z)) ⁻¹' Set.Ioi a =
      ⋃ m : ℕ, {z : Z | a < g z (seq m z)} := by
    ext z
    simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_ofPred_eq]
    have hbdd : BddAbove (g z '' Φ z) := ((hcl z).isCompact.image (hg_cont z)).bddAbove
    refine ⟨fun ha ↦ ?_, fun ⟨m, hm⟩ ↦ hm.trans_le (le_csSup hbdd ⟨seq m z, hseq_mem m z, rfl⟩)⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, hax⟩ := exists_lt_of_lt_csSup ((hne z).image _) ha
    have hcl_eq : x ∈ closure (Set.range (fun m ↦ seq m z)) := by rw [← hseq_dense z]; exact hx
    have hmeet : (closure (Set.range (fun m ↦ seq m z)) ∩ {y | a < g z y}).Nonempty :=
      ⟨x, hcl_eq, hax⟩
    obtain ⟨y, ⟨m, rfl⟩, hmU⟩ :=
      (closure_inter_open_nonempty_iff (isOpen_lt continuous_const (hg_cont z))).mp hmeet
    exact ⟨m, hmU⟩
  rw [heq]
  exact MeasurableSet.iUnion fun m ↦ measurableSet_lt measurable_const (hterm_meas m)

/-- **Measurable $\varepsilon$-maximizer selection**: given an Effros-measurable multifunction
$\Phi : Z \to \mathcal{P}(X)$ with nonempty closed values in a compact Polish Borel space $X$ and a
Carathéodory function $g : Z \to X \to \mathbb{R}$, for every $\varepsilon > 0$ there exists a
measurable selector `sel : Z → X` with `sel z ∈ Φ z` and
$\sup_{x \in \Phi(z)} g(z, x) - \varepsilon \le g(z, \mathrm{sel}(z))$ for all $z \in Z$. -/
theorem exists_measurable_eps_argmax_of_caratheodory {Z X : Type*} [MeasurableSpace Z]
    [TopologicalSpace X] [PolishSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {Φ : Z → Set X} {g : Z → X → ℝ}
    (hcl : ∀ z, IsClosed (Φ z)) (hne : ∀ z, (Φ z).Nonempty)
    (hmeas : MeasureTheory.IsEffrosMeasurable Φ)
    (hg_meas : ∀ x, Measurable (fun z ↦ g z x))
    (hg_cont : ∀ z, Continuous (fun x ↦ g z x))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ sel : Z → X, Measurable sel ∧ (∀ z, sel z ∈ Φ z) ∧
      (∀ z, sSup (g z '' Φ z) - ε ≤ g z (sel z)) := by
  classical
  obtain ⟨seq, hseq_meas, hseq_mem, hseq_dense⟩ :=
    MeasureTheory.exists_castaing_seq hne hcl hmeas
  have hjoint : Measurable (fun p : Z × X ↦ g p.1 p.2) :=
    measurable_caratheodory_uncurry hg_meas hg_cont
  have hterm_meas (m : ℕ) : Measurable (fun z ↦ g z (seq m z)) :=
    hjoint.comp (measurable_id.prodMk (hseq_meas m))
  have hv_meas : Measurable (fun z ↦ sSup (g z '' Φ z)) :=
    measurable_sSup_of_caratheodory hcl hne hmeas hg_meas hg_cont
  have hex (z : Z) : ∃ m : ℕ, sSup (g z '' Φ z) - ε ≤ g z (seq m z) := by
    obtain ⟨_, ⟨x, hx, rfl⟩, hax⟩ :=
      exists_lt_of_lt_csSup ((hne z).image _) (sub_lt_self _ hε)
    have hcl_eq : x ∈ closure (Set.range (fun m ↦ seq m z)) := by rw [← hseq_dense z]; exact hx
    have hmeet : (closure (Set.range (fun m ↦ seq m z)) ∩
        {y | sSup (g z '' Φ z) - ε < g z y}).Nonempty := ⟨x, hcl_eq, hax⟩
    obtain ⟨_, ⟨m, rfl⟩, hm⟩ :=
      (closure_inter_open_nonempty_iff (isOpen_lt continuous_const (hg_cont z))).mp hmeet
    exact ⟨m, le_of_lt hm⟩
  let idx : Z → ℕ := fun z ↦ Nat.find (hex z)
  have hidx_meas : Measurable idx :=
    measurable_find hex fun m ↦ measurableSet_le (hv_meas.sub measurable_const) (hterm_meas m)
  have heval : Measurable (fun q : Z × ℕ ↦ seq q.2 q.1) :=
    measurable_from_prod_countable_left fun m ↦ hseq_meas m
  exact ⟨fun z ↦ seq (idx z) z, heval.comp (measurable_id.prodMk hidx_meas),
    fun z ↦ hseq_mem (idx z) z, fun z ↦ Nat.find_spec (hex z)⟩

end MeasurableSelection

/-! ### Weak* Compactness, Metrizability, and Parametric Integral Continuity -/

section ParametricIntegrals

/-- On a compact Hausdorff Borel space $\Xi$, `ProbabilityMeasure Ξ` equipped with the topology of
weak convergence is compact. -/
theorem compactSpace_probabilityMeasure (Ξ : Type*) [TopologicalSpace Ξ] [CompactSpace Ξ]
    [T2Space Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ] :
    CompactSpace (ProbabilityMeasure Ξ) := inferInstance

/-- On a compact metrizable Borel space $\Xi$, the topology of weak convergence on
`ProbabilityMeasure Ξ` is metrizable. -/
theorem metrizableSpace_probabilityMeasure (Ξ : Type*) [TopologicalSpace Ξ] [CompactSpace Ξ]
    [MetrizableSpace Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ] :
    MetrizableSpace (ProbabilityMeasure Ξ) := by
  let _ := metrizableSpaceMetric Ξ
  have : SecondCountableTopology Ξ := UniformSpace.secondCountable_of_separable Ξ
  exact inferInstance

/-- On a compact metrizable Borel space $\Xi$, `ProbabilityMeasure Ξ` is a Polish space. -/
theorem polishSpace_probabilityMeasure (Ξ : Type*) [TopologicalSpace Ξ] [CompactSpace Ξ]
    [MetrizableSpace Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ] :
    PolishSpace (ProbabilityMeasure Ξ) := by
  have : MetrizableSpace (ProbabilityMeasure Ξ) := metrizableSpace_probabilityMeasure Ξ
  let _ := metrizableSpaceMetric (ProbabilityMeasure Ξ)
  have : SecondCountableTopology (ProbabilityMeasure Ξ) :=
    UniformSpace.secondCountable_of_separable (ProbabilityMeasure Ξ)
  exact inferInstance

/-- On a compact metrizable Borel space $\Xi$, the Giry $\sigma$-algebra on
`ProbabilityMeasure Ξ` coincides with its weak Borel $\sigma$-algebra. -/
theorem borelSpace_probabilityMeasure (Ξ : Type*) [TopologicalSpace Ξ] [CompactSpace Ξ]
    [MetrizableSpace Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ] :
    BorelSpace (ProbabilityMeasure Ξ) := by
  have : PolishSpace (ProbabilityMeasure Ξ) := polishSpace_probabilityMeasure Ξ
  exact TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace

/-- Joint convergence of integrals under uniform norm convergence in $C(\Xi, \mathbb{R})$ and weak
convergence in `ProbabilityMeasure Ξ` on a compact space $\Xi$: if $\varphi_n \to \varphi$ and
$\gamma_n \to \gamma$, then $\int_\Xi \varphi_n\,\mathrm{d}\gamma_n \to \int_\Xi
\varphi\,\mathrm{d}\gamma$. -/
theorem tendsto_integral_of_tendsto_continuousMap_of_tendsto_probabilityMeasure
    {Ξ : Type*} [TopologicalSpace Ξ] [CompactSpace Ξ] [MeasurableSpace Ξ]
    [OpensMeasurableSpace Ξ] {φSeq : ℕ → C(Ξ, ℝ)} {φ : C(Ξ, ℝ)}
    {γSeq : ℕ → ProbabilityMeasure Ξ} {γ : ProbabilityMeasure Ξ}
    (hφ : Tendsto φSeq atTop (𝓝 φ)) (hγ : Tendsto γSeq atTop (𝓝 γ)) :
    Tendsto (fun n ↦ ∫ ξ, φSeq n ξ ∂(γSeq n : Measure Ξ)) atTop
      (𝓝 (∫ ξ, φ ξ ∂(γ : Measure Ξ))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hdist_φ : ∀ᶠ n in atTop, dist (φSeq n) φ < ε / 2 :=
    (Metric.tendsto_nhds.mp hφ) (ε / 2) (half_pos hε)
  let φB : Ξ →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact φ
  have hγ_int : Tendsto (fun n ↦ ∫ ξ, φB ξ ∂(γSeq n : Measure Ξ)) atTop
      (𝓝 (∫ ξ, φB ξ ∂(γ : Measure Ξ))) :=
    ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction φB).tendsto γ).comp hγ
  have hdist_γ : ∀ᶠ n in atTop,
      dist (∫ ξ, φ ξ ∂(γSeq n : Measure Ξ)) (∫ ξ, φ ξ ∂(γ : Measure Ξ)) < ε / 2 := by
    simpa [φB] using (Metric.tendsto_nhds.mp hγ_int) (ε / 2) (half_pos hε)
  filter_upwards [hdist_φ, hdist_γ] with n hnφ hnγ
  have hint_n : Integrable (φSeq n) (γSeq n : Measure Ξ) :=
    (BoundedContinuousFunction.mkOfCompact (φSeq n)).integrable _
  have hint_φ : Integrable φ (γSeq n : Measure Ξ) := φB.integrable _
  have hdiff : dist (∫ ξ, φSeq n ξ ∂(γSeq n : Measure Ξ)) (∫ ξ, φ ξ ∂(γSeq n : Measure Ξ)) ≤
      dist (φSeq n) φ := by
    rw [dist_eq_norm, ← integral_sub hint_n hint_φ]
    have hbound : ‖∫ ξ, (φSeq n ξ - φ ξ) ∂(γSeq n : Measure Ξ)‖ ≤
        dist (φSeq n) φ * (γSeq n : Measure Ξ).real Set.univ :=
      norm_integral_le_of_norm_le_const (Eventually.of_forall fun ξ ↦ by
        rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist ξ)
    simpa using hbound
  calc dist (∫ ξ, φSeq n ξ ∂(γSeq n : Measure Ξ)) (∫ ξ, φ ξ ∂(γ : Measure Ξ))
      ≤ dist (∫ ξ, φSeq n ξ ∂(γSeq n : Measure Ξ)) (∫ ξ, φ ξ ∂(γSeq n : Measure Ξ)) +
          dist (∫ ξ, φ ξ ∂(γSeq n : Measure Ξ)) (∫ ξ, φ ξ ∂(γ : Measure Ξ)) :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt (hdiff.trans hnφ.le) hnγ
    _ = ε := add_halves ε

/-- Joint continuity of single-measure parametric expectation: for any topological parameter space
$\Lambda$ and compact space $\Xi$ with measurable open sets, if $g : \Lambda \times \Xi \to
\mathbb{R}$ is jointly continuous, then $(P, l) \mapsto \int_\Xi g(l, \xi)\,\mathrm{d}P$ is jointly
continuous on `ProbabilityMeasure Ξ × Λ`. -/
theorem continuous_integral_parametric {Λ Ξ : Type*} [TopologicalSpace Λ]
    [TopologicalSpace Ξ] [CompactSpace Ξ] [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ]
    {g : Λ × Ξ → ℝ} (hg : Continuous g) :
    Continuous (fun p : ProbabilityMeasure Ξ × Λ ↦ ∫ ξ, g (p.2, ξ) ∂(p.1 : Measure Ξ)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨P₀, l₀⟩
  rw [Metric.continuousAt_iff']
  intro ε hε
  let G : C(Λ, C(Ξ, ℝ)) := ContinuousMap.curry ⟨g, hg⟩
  have hG_cont : ∀ᶠ l in 𝓝 l₀, dist (G l) (G l₀) < ε / 2 :=
    Metric.continuousAt_iff'.mp G.continuous.continuousAt (ε / 2) (half_pos hε)
  let φ₀ : Ξ →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact (G l₀)
  have hP_cont : ∀ᶠ P : ProbabilityMeasure Ξ in 𝓝 P₀,
      dist (∫ ξ, φ₀ ξ ∂(P : Measure Ξ)) (∫ ξ, φ₀ ξ ∂(P₀ : Measure Ξ)) < ε / 2 :=
    Metric.continuousAt_iff'.mp
      ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction φ₀).continuousAt
        (x := P₀))
      (ε / 2) (half_pos hε)
  have hprod : ∀ᶠ p : ProbabilityMeasure Ξ × Λ in 𝓝 (P₀, l₀),
      dist (∫ ξ, φ₀ ξ ∂(p.1 : Measure Ξ)) (∫ ξ, φ₀ ξ ∂(P₀ : Measure Ξ)) < ε / 2 ∧
        dist (G p.2) (G l₀) < ε / 2 := by
    rw [nhds_prod_eq]; exact hP_cont.prod_mk hG_cont
  filter_upwards [hprod] with ⟨P, l⟩ ⟨hP, hl⟩
  have hint_l : Integrable (fun ξ ↦ g (l, ξ)) (P : Measure Ξ) :=
    (BoundedContinuousFunction.mkOfCompact (G l)).integrable _
  have hint_0 : Integrable (fun ξ ↦ g (l₀, ξ)) (P : Measure Ξ) := φ₀.integrable _
  have hdiff : dist (∫ ξ, g (l, ξ) ∂(P : Measure Ξ)) (∫ ξ, g (l₀, ξ) ∂(P : Measure Ξ)) ≤
      dist (G l) (G l₀) := by
    rw [dist_eq_norm, ← integral_sub hint_l hint_0]
    have hbound : ‖∫ ξ, (g (l, ξ) - g (l₀, ξ)) ∂(P : Measure Ξ)‖ ≤
        dist (G l) (G l₀) * (P : Measure Ξ).real Set.univ :=
      norm_integral_le_of_norm_le_const (Eventually.of_forall fun ξ ↦ by
        rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist (f := G l) (g := G l₀) ξ)
    simpa using hbound
  have hP' : dist (∫ ξ, g (l₀, ξ) ∂(P : Measure Ξ)) (∫ ξ, g (l₀, ξ) ∂(P₀ : Measure Ξ)) <
      ε / 2 := by simpa [φ₀, G] using hP
  calc dist (∫ ξ, g (l, ξ) ∂(P : Measure Ξ)) (∫ ξ, g (l₀, ξ) ∂(P₀ : Measure Ξ))
      ≤ dist (∫ ξ, g (l, ξ) ∂(P : Measure Ξ)) (∫ ξ, g (l₀, ξ) ∂(P : Measure Ξ)) +
          dist (∫ ξ, g (l₀, ξ) ∂(P : Measure Ξ)) (∫ ξ, g (l₀, ξ) ∂(P₀ : Measure Ξ)) :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt (hdiff.trans hl.le) hP'
    _ = ε := add_halves ε

/-- Joint continuity of product-measure parametric expectation: for any topological space $\Lambda$
and second-countable compact Borel spaces $U$ and $\Xi$, if $g : \Lambda \times U \times \Xi \to
\mathbb{R}$ is jointly continuous, then
$(P, \mu, l) \mapsto \int_{U \times \Xi} g(l, u, \xi)\,\mathrm{d}(\mu \otimes P)$ is jointly
continuous. -/
theorem continuous_prod_integral_parametric {Λ U Ξ : Type*} [TopologicalSpace Λ]
    [TopologicalSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    [SecondCountableTopology U]
    [TopologicalSpace Ξ] [CompactSpace Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ]
    [SecondCountableTopology Ξ]
    {g : Λ × U × Ξ → ℝ} (hg : Continuous g) :
    Continuous (fun q : ProbabilityMeasure Ξ × ProbabilityMeasure U × Λ ↦
      ∫ p : U × Ξ, g (q.2.2, p.1, p.2) ∂((q.2.1 : Measure U).prod (q.1 : Measure Ξ))) := by
  have heq : (fun q : ProbabilityMeasure Ξ × ProbabilityMeasure U × Λ ↦
      ∫ p : U × Ξ, g (q.2.2, p.1, p.2) ∂((q.2.1 : Measure U).prod (q.1 : Measure Ξ))) =
      fun q ↦ ∫ u : U, (∫ ξ : Ξ, g (q.2.2, u, ξ) ∂(q.1 : Measure Ξ)) ∂(q.2.1 : Measure U) := by
    ext ⟨P, μ, l⟩
    let hslice : C(U × Ξ, ℝ) :=
      ⟨fun p ↦ g (l, p.1, p.2), hg.comp (continuous_const.prodMk continuous_id)⟩
    exact integral_prod (fun p ↦ g (l, p.1, p.2))
      ((BoundedContinuousFunction.mkOfCompact hslice).integrable _)
  rw [heq]
  have hinner : Continuous (fun r : (ProbabilityMeasure Ξ × Λ) × U ↦
      ∫ ξ : Ξ, g (r.1.2, r.2, ξ) ∂(r.1.1 : Measure Ξ)) := by
    have hg' : Continuous (fun s : (Λ × U) × Ξ ↦ g (s.1.1, s.1.2, s.2)) :=
      hg.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
    exact (continuous_integral_parametric hg').comp
      (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  exact (continuous_integral_parametric hinner).comp
    (continuous_snd.fst.prodMk (continuous_fst.prodMk continuous_snd.snd))

end ParametricIntegrals

/-! ### Saddle-Point Optimality Characterization and Probability-Measure Minimax Engines -/

section MinimaxSaddlePoints

/-- **Saddle-point optimality and minimax equality characterization**: on nonempty sets
$X \subseteq E_1$ and $Y \subseteq E_2$ with bounded row and column slices, a pair $(x^*, y^*)$
satisfies `xStar ∈ X ∧ yStar ∈ Y ∧ IsSaddlePointOn X Y f xStar yStar` if and only if $x^* \in X$
minimizes $x \mapsto \sup_{y \in Y} f(x, y)$ over $X$, $y^* \in Y$ maximizes
$y \mapsto \inf_{x \in X} f(x, y)$ over $Y$, and
`GameTheory.minimaxValue X Y f = GameTheory.maximinValue X Y f`. -/
theorem isSaddlePointOn_iff_opt_and_minimax_eq_maximin {E₁ E₂ : Type*}
    {X : Set E₁} {Y : Set E₂} {f : E₁ → E₂ → ℝ} {xStar : E₁} {yStar : E₂}
    (hbdd_above : ∀ x ∈ X, BddAbove ((fun y ↦ f x y) '' Y))
    (hbdd_below : ∀ y ∈ Y, BddBelow ((fun x ↦ f x y) '' X)) :
    (xStar ∈ X ∧ yStar ∈ Y ∧ IsSaddlePointOn X Y f xStar yStar) ↔
      (xStar ∈ X ∧ yStar ∈ Y ∧
        IsMinOn (fun x ↦ sSup ((fun y ↦ f x y) '' Y)) X xStar ∧
        IsMaxOn (fun y ↦ sInf ((fun x ↦ f x y) '' X)) Y yStar ∧
        GameTheory.minimaxValue X Y f = GameTheory.maximinValue X Y f) := by
  constructor
  · rintro ⟨hx, hy, hsaddle⟩
    have hmin : IsMinOn (fun x ↦ sSup ((fun y ↦ f x y) '' Y)) X xStar := fun x hx' ↦ by
      refine csSup_le (Set.Nonempty.image _ ⟨yStar, hy⟩) ?_
      rintro _ ⟨y, hy', rfl⟩
      exact (hsaddle x hx' y hy').trans (le_csSup (hbdd_above x hx') ⟨yStar, hy, rfl⟩)
    have hmax : IsMaxOn (fun y ↦ sInf ((fun x ↦ f x y) '' X)) Y yStar := fun y hy' ↦ by
      refine le_csInf (Set.Nonempty.image _ ⟨xStar, hx⟩) ?_
      rintro _ ⟨x, hx', rfl⟩
      exact (csInf_le (hbdd_below y hy') ⟨xStar, hx, rfl⟩).trans (hsaddle x hx' y hy')
    exact ⟨hx, hy, hmin, hmax,
      (GameTheory.maximinValue_eq_minimaxValue_of_isSaddlePointOn
        hx hy hsaddle hbdd_below hbdd_above).symm⟩
  · rintro ⟨hx, hy, hmin, hmax, hval⟩
    refine ⟨hx, hy, fun x hx' y hy' ↦ ?_⟩
    have hminimax_eq : GameTheory.minimaxValue X Y f = sSup ((fun y' ↦ f xStar y') '' Y) := by
      rw [GameTheory.minimaxValue_def]
      refine le_antisymm (csInf_le ⟨sSup ((fun y' ↦ f xStar y') '' Y), ?_⟩ ⟨xStar, hx, rfl⟩)
        (le_csInf (Set.Nonempty.image _ ⟨xStar, hx⟩) ?_)
      · rintro _ ⟨x₁, hx₁, rfl⟩; exact isMinOn_iff.mp hmin x₁ hx₁
      · rintro _ ⟨x₁, hx₁, rfl⟩; exact isMinOn_iff.mp hmin x₁ hx₁
    have hmaximin_eq : GameTheory.maximinValue X Y f = sInf ((fun x' ↦ f x' yStar) '' X) := by
      rw [GameTheory.maximinValue_def]
      refine le_antisymm (csSup_le (Set.Nonempty.image _ ⟨yStar, hy⟩) ?_)
        (le_csSup ⟨sInf ((fun x' ↦ f x' yStar) '' X), ?_⟩ ⟨yStar, hy, rfl⟩)
      · rintro _ ⟨y₁, hy₁, rfl⟩; exact isMaxOn_iff.mp hmax y₁ hy₁
      · rintro _ ⟨y₁, hy₁, rfl⟩; exact isMaxOn_iff.mp hmax y₁ hy₁
    calc f xStar y
        ≤ sSup ((fun y' ↦ f xStar y') '' Y) := le_csSup (hbdd_above xStar hx) ⟨y, hy', rfl⟩
      _ = sInf ((fun x' ↦ f x' yStar) '' X) := hminimax_eq.symm.trans (hval.trans hmaximin_eq)
      _ ≤ f x yStar := csInf_le (hbdd_below yStar hy) ⟨x, hx', rfl⟩

/-- At any feasible saddle point $(x^*, y^*) \in X \times Y$ under bounded row and column slices,
both `GameTheory.minimaxValue X Y f` and `GameTheory.maximinValue X Y f` equal $f(x^*, y^*)$. -/
theorem minimaxValue_eq_maximinValue_of_isSaddlePointOn {E₁ E₂ : Type*}
    {X : Set E₁} {Y : Set E₂} {f : E₁ → E₂ → ℝ} {xStar : E₁} {yStar : E₂}
    (hx : xStar ∈ X) (hy : yStar ∈ Y) (hsaddle : IsSaddlePointOn X Y f xStar yStar)
    (hbdd_above : ∀ x ∈ X, BddAbove ((fun y ↦ f x y) '' Y))
    (hbdd_below : ∀ y ∈ Y, BddBelow ((fun x ↦ f x y) '' X)) :
    GameTheory.minimaxValue X Y f = GameTheory.maximinValue X Y f ∧
      GameTheory.minimaxValue X Y f = f xStar yStar ∧
      GameTheory.maximinValue X Y f = f xStar yStar :=
  ⟨(GameTheory.maximinValue_eq_minimaxValue_of_isSaddlePointOn
      hx hy hsaddle hbdd_below hbdd_above).symm,
    GameTheory.minimaxValue_eq_of_isSaddlePointOn hx hy hsaddle hbdd_above,
    GameTheory.maximinValue_eq_of_isSaddlePointOn hx hy hsaddle hbdd_below⟩

/-- **Sion's minimax theorem in `EReal`** (symmetric compactness of $X$ or $Y$): if $X \subseteq E$
and $Y \subseteq F$ are nonempty convex subsets of real topological vector spaces, at least one of
$X$ or $Y$ is compact, $f(\cdot, y)$ is continuous and convex on $X$, and $f(x, \cdot)$ is
continuous and concave on $Y$, then
$\inf_{x \in X} \sup_{y \in Y} f(x, y) = \sup_{y \in Y} \inf_{x \in X} f(x, y)$ in `EReal`. -/
theorem iInf_iSup_eq_iSup_iInf_sion {E F : Type*}
    [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Module ℝ F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F]
    {X : Set E} {Y : Set F} {f : E → F → ℝ}
    (hX_ne : X.Nonempty) (hY_ne : Y.Nonempty) (hX_conv : Convex ℝ X) (hY_conv : Convex ℝ Y)
    (hcomp : IsCompact X ∨ IsCompact Y)
    (hcont_x : ∀ y ∈ Y, ContinuousOn (fun x ↦ f x y) X)
    (hconv : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ f x y))
    (hcont_y : ∀ x ∈ X, ContinuousOn (fun y ↦ f x y) Y)
    (hconc : ∀ x ∈ X, ConcaveOn ℝ Y (fun y ↦ f x y)) :
    (⨅ x ∈ X, ⨆ y ∈ Y, (f x y : EReal)) = ⨆ y ∈ Y, ⨅ x ∈ X, (f x y : EReal) := by
  rcases hcomp with hX_comp | hY_comp
  · exact Sion.minimax' (X := X) (Y := Y) (f := fun x y ↦ (f x y : EReal)) hX_ne hX_conv hX_comp
      (fun y hy ↦ continuous_coe_real_ereal.comp_lowerSemicontinuousOn
        (hcont_x y hy).lowerSemicontinuousOn EReal.coe_strictMono.monotone)
      (fun y hy ↦
        (hconv y hy).quasiconvexOn.monotone_comp (g := Real.toEReal) EReal.coe_strictMono.monotone)
      hY_conv
      (fun x hx ↦ continuous_coe_real_ereal.comp_upperSemicontinuousOn
        (hcont_y x hx).upperSemicontinuousOn EReal.coe_strictMono.monotone)
      (fun x hx ↦
        (hconc x hx).quasiconcaveOn.monotone_comp (g := Real.toEReal) EReal.coe_strictMono.monotone)
  · exact (Optimization.iSup_iInf_eq_iInf_iSup_of_convexOn_concaveOn
      hY_ne hY_conv hY_comp hcont_x hconv hcont_y hconc).symm

/-- **Sion's minimax theorem on `ℝ`**: if $X \subseteq E$ is nonempty and convex, $Y \subseteq F$
is nonempty, compact, and convex in real topological vector spaces, $f(\cdot, y)$ is bounded below,
continuous, and convex on $X$ for each $y \in Y$, and $f(x, \cdot)$ is continuous and concave on
$Y$ for each $x \in X$, then `GameTheory.minimaxValue X Y f = GameTheory.maximinValue X Y f`. -/
theorem minimaxValue_eq_maximinValue_sion {E F : Type*}
    [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Module ℝ F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F]
    {X : Set E} {Y : Set F} {f : E → F → ℝ}
    (hX_ne : X.Nonempty) (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y)
    (hbdd_below : ∀ y ∈ Y, BddBelow ((fun x ↦ f x y) '' X))
    (hcont_x : ∀ y ∈ Y, ContinuousOn (fun x ↦ f x y) X)
    (hconv : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ f x y))
    (hcont_y : ∀ x ∈ X, ContinuousOn (fun y ↦ f x y) Y)
    (hconc : ∀ x ∈ X, ConcaveOn ℝ Y (fun y ↦ f x y)) :
    GameTheory.minimaxValue X Y f = GameTheory.maximinValue X Y f :=
  (Optimization.maximinValue_eq_minimaxValue_of_convexOn_concaveOn
    hX_ne hY_ne hY_comp hbdd_below hcont_x hconv hcont_y hconc).symm

private lemma ereal_sInf_eq_ciInf_image {α : Type*} {s : Set α} {g : α → ℝ}
    (hs : s.Nonempty) (hbdd : BddBelow (g '' s)) :
    ((sInf (g '' s) : ℝ) : EReal) = ⨅ x ∈ s, (g x : EReal) := by
  refine le_antisymm (le_iInf₂ fun x hx ↦ EReal.coe_le_coe_iff.mpr (csInf_le hbdd ⟨x, hx, rfl⟩)) ?_
  obtain ⟨x₀, hx₀⟩ := hs
  obtain ⟨b, hb⟩ := hbdd
  have htop : (⨅ x ∈ s, (g x : EReal)) ≠ ⊤ :=
    (lt_of_le_of_lt (iInf₂_le x₀ hx₀) (EReal.coe_lt_top _)).ne
  have hbot : (⨅ x ∈ s, (g x : EReal)) ≠ ⊥ :=
    (lt_of_lt_of_le (EReal.bot_lt_coe b)
      (le_iInf₂ fun x hx ↦ EReal.coe_le_coe_iff.mpr (hb ⟨x, hx, rfl⟩))).ne'
  have hm : (((⨅ x ∈ s, (g x : EReal)).toReal : ℝ) : EReal) = ⨅ x ∈ s, (g x : EReal) :=
    EReal.coe_toReal htop hbot
  rw [← hm]
  refine EReal.coe_le_coe_iff.mpr (le_csInf (Set.Nonempty.image g ⟨x₀, hx₀⟩) ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact EReal.coe_le_coe_iff.mp (hm.trans_le (iInf₂_le x hx))

private lemma ereal_sSup_eq_ciSup_image {α : Type*} {s : Set α} {g : α → ℝ}
    (hs : s.Nonempty) (hbdd : BddAbove (g '' s)) :
    ((sSup (g '' s) : ℝ) : EReal) = ⨆ x ∈ s, (g x : EReal) := by
  refine le_antisymm ?_ (iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.mpr (le_csSup hbdd ⟨x, hx, rfl⟩))
  obtain ⟨x₀, hx₀⟩ := hs
  obtain ⟨B, hB⟩ := hbdd
  have hbot : (⨆ x ∈ s, (g x : EReal)) ≠ ⊥ :=
    (lt_of_lt_of_le (EReal.bot_lt_coe _) (le_iSup₂_of_le x₀ hx₀ le_rfl)).ne'
  have htop : (⨆ x ∈ s, (g x : EReal)) ≠ ⊤ :=
    (lt_of_le_of_lt (iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.mpr (hB ⟨x, hx, rfl⟩))
      (EReal.coe_lt_top B)).ne
  have hM : (((⨆ x ∈ s, (g x : EReal)).toReal : ℝ) : EReal) = ⨆ x ∈ s, (g x : EReal) :=
    EReal.coe_toReal htop hbot
  rw [← hM]
  refine EReal.coe_le_coe_iff.mpr (csSup_le (Set.Nonempty.image g ⟨x₀, hx₀⟩) ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact EReal.coe_le_coe_iff.mp ((le_iSup₂_of_le x hx le_rfl).trans_eq hM.symm)

/-- **Randomized probability-measure saddle-point theorem**: let $U$ and $\Xi$ be nonempty compact
metrizable Borel spaces, let $P_{\mathrm{Set}} \subseteq \mathcal{P}(\Xi)$ be nonempty, weakly
closed, and $\mathbb{R}_{\ge 0}$-convex in `MeasureTheory.Measure`, and let
$\varphi : U \times \Xi \to \mathbb{R}$ be jointly continuous. For
$L(\mu, P) = \int_{U \times \Xi} \varphi\,\mathrm{d}(\mu \otimes P)$, the inner infimum over
randomized laws $\mu \in \mathcal{P}(U)$ equals the infimum over pure actions $u \in U$, strong
minimax equality holds, and a saddle point $(\mu^*, P^*) \in \mathcal{P}(U) \times
P_{\mathrm{Set}}$ exists. -/
theorem exists_saddlePoint_randomized_measure {U Ξ : Type*}
    [TopologicalSpace U] [CompactSpace U] [MetrizableSpace U] [MeasurableSpace U] [BorelSpace U]
    [Nonempty U]
    [TopologicalSpace Ξ] [CompactSpace Ξ] [MetrizableSpace Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ]
    {PSet : Set (ProbabilityMeasure Ξ)} {φ : U × Ξ → ℝ}
    (hP_ne : PSet.Nonempty) (hP_cl : IsClosed PSet)
    (hP_conv : Convex ℝ≥0 (((↑) : ProbabilityMeasure Ξ → Measure Ξ) '' PSet))
    (hφ : Continuous φ) :
    let L : ProbabilityMeasure U → ProbabilityMeasure Ξ → ℝ :=
      fun μ P ↦ ∫ p : U × Ξ, φ p ∂((μ : Measure U).prod (P : Measure Ξ))
    sSup ((fun P : ProbabilityMeasure Ξ ↦ sInf ((fun μ ↦ L μ P) '' Set.univ)) '' PSet) =
        sSup ((fun P : ProbabilityMeasure Ξ ↦
          sInf ((fun u : U ↦ ∫ ξ, φ (u, ξ) ∂(P : Measure Ξ)) '' Set.univ)) '' PSet) ∧
      sInf ((fun μ ↦ sSup ((fun P : ProbabilityMeasure Ξ ↦ L μ P) '' PSet)) '' Set.univ) =
        sSup ((fun P : ProbabilityMeasure Ξ ↦ sInf ((fun μ ↦ L μ P) '' Set.univ)) '' PSet) ∧
      (∃ μStar : ProbabilityMeasure U, ∃ PStar ∈ PSet,
        IsSaddlePointOn Set.univ PSet L μStar PStar) := by
  intro L
  have : SecondCountableTopology U := by
    let _ := metrizableSpaceMetric U; exact UniformSpace.secondCountable_of_separable U
  have : SecondCountableTopology Ξ := by
    let _ := metrizableSpaceMetric Ξ; exact UniformSpace.secondCountable_of_separable Ξ
  have : T2Space U := by let _ := metrizableSpaceMetric U; infer_instance
  have : T2Space Ξ := by let _ := metrizableSpaceMetric Ξ; infer_instance
  obtain ⟨P₀, hP₀⟩ := hP_ne
  have hP_ne' : PSet.Nonempty := ⟨P₀, hP₀⟩
  have : Nonempty Ξ := P₀.nonempty
  obtain ⟨u₀⟩ := ‹Nonempty U›
  let δ₀ : ProbabilityMeasure U := ⟨Measure.dirac u₀, Measure.dirac.isProbabilityMeasure⟩
  have hPU_ne : (Set.univ : Set (ProbabilityMeasure U)).Nonempty := ⟨δ₀, mem_univ _⟩
  have : CompactSpace (ProbabilityMeasure U) := compactSpace_probabilityMeasure U
  have : CompactSpace (ProbabilityMeasure Ξ) := compactSpace_probabilityMeasure Ξ
  have hfub_l (μ : ProbabilityMeasure U) (P : ProbabilityMeasure Ξ) :
      L μ P = ∫ u : U, (∫ ξ : Ξ, φ (u, ξ) ∂(P : Measure Ξ)) ∂(μ : Measure U) :=
    integral_prod φ ((BoundedContinuousFunction.mkOfCompact ⟨φ, hφ⟩).integrable _)
  have hfub_r (μ : ProbabilityMeasure U) (P : ProbabilityMeasure Ξ) :
      L μ P = ∫ ξ : Ξ, (∫ u : U, φ (u, ξ) ∂(μ : Measure U)) ∂(P : Measure Ξ) :=
    integral_prod_symm φ ((BoundedContinuousFunction.mkOfCompact ⟨φ, hφ⟩).integrable _)
  have hdirac_red (P : ProbabilityMeasure Ξ) :
      sInf ((fun μ ↦ L μ P) '' Set.univ) =
        sInf ((fun u : U ↦ ∫ ξ, φ (u, ξ) ∂(P : Measure Ξ)) '' Set.univ) := by
    let gP : C(U, ℝ) :=
      ⟨fun u ↦ ∫ ξ, φ (u, ξ) ∂(P : Measure Ξ),
        (continuous_integral_parametric hφ).comp (continuous_const.prodMk continuous_id)⟩
    have hbdd_u : BddBelow ((fun u : U ↦ gP u) '' Set.univ) :=
      (isCompact_univ.image gP.continuous).bddBelow
    have hL_cont : Continuous (fun μ : ProbabilityMeasure U ↦ L μ P) := by
      have heq : (fun μ : ProbabilityMeasure U ↦ L μ P) =
          fun μ : ProbabilityMeasure U ↦
            ∫ u, (BoundedContinuousFunction.mkOfCompact gP) u ∂(μ : Measure U) :=
        funext fun μ ↦ hfub_l μ P
      rw [heq]; exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction _
    have hbdd_μ : BddBelow ((fun μ : ProbabilityMeasure U ↦ L μ P) '' Set.univ) :=
      (isCompact_univ.image hL_cont).bddBelow
    refine le_antisymm (le_csInf (Set.univ_nonempty.image _) ?_)
      (le_csInf (hPU_ne.image _) ?_)
    · rintro _ ⟨u, -, rfl⟩
      let δu : ProbabilityMeasure U := ⟨Measure.dirac u, Measure.dirac.isProbabilityMeasure⟩
      have hδ_eq : L δu P = ∫ ξ, φ (u, ξ) ∂(P : Measure Ξ) :=
        (hfub_l δu P).trans (integral_dirac' gP u gP.continuous.stronglyMeasurable)
      change sInf ((fun μ ↦ L μ P) '' Set.univ) ≤ ∫ ξ, φ (u, ξ) ∂(P : Measure Ξ)
      rw [← hδ_eq]
      exact csInf_le hbdd_μ ⟨δu, mem_univ _, rfl⟩
    · rintro _ ⟨μ, -, rfl⟩
      change sInf ((fun u : U ↦ ∫ ξ, φ (u, ξ) ∂(P : Measure Ξ)) '' Set.univ) ≤ L μ P
      rw [hfub_l μ P]
      calc sInf ((fun u' : U ↦ gP u') '' Set.univ)
          = ∫ _ : U, sInf ((fun u' : U ↦ gP u') '' Set.univ) ∂(μ : Measure U) := by simp
        _ ≤ ∫ u : U, gP u ∂(μ : Measure U) :=
            integral_mono (integrable_const _)
              ((BoundedContinuousFunction.mkOfCompact gP).integrable _)
              fun u ↦ csInf_le hbdd_u ⟨u, mem_univ _, rfl⟩
  have hpart1 :
      sSup ((fun P : ProbabilityMeasure Ξ ↦ sInf ((fun μ ↦ L μ P) '' Set.univ)) '' PSet) =
        sSup ((fun P : ProbabilityMeasure Ξ ↦
          sInf ((fun u : U ↦ ∫ ξ, φ (u, ξ) ∂(P : Measure Ξ)) '' Set.univ)) '' PSet) := by
    have hfun : (fun P : ProbabilityMeasure Ξ ↦ sInf ((fun μ ↦ L μ P) '' Set.univ)) =
        fun P : ProbabilityMeasure Ξ ↦
          sInf ((fun u : U ↦ ∫ ξ, φ (u, ξ) ∂(P : Measure Ξ)) '' Set.univ) :=
      funext hdirac_red
    rw [hfun]
  let _ : LocallyConvexSpace ℝ (WeakDual ℝ (U →ᵇ ℝ)) := weakDual_locallyConvexSpace (U →ᵇ ℝ)
  let _ : LocallyConvexSpace ℝ (WeakDual ℝ (Ξ →ᵇ ℝ)) := weakDual_locallyConvexSpace (Ξ →ᵇ ℝ)
  let embU : ProbabilityMeasure U → WeakDual ℝ (U →ᵇ ℝ) := ProbabilityMeasure.toWeakDualBCF
  let embΞ : ProbabilityMeasure Ξ → WeakDual ℝ (Ξ →ᵇ ℝ) := ProbabilityMeasure.toWeakDualBCF
  let Xw : Set (WeakDual ℝ (U →ᵇ ℝ)) := embU '' Set.univ
  let Yw : Set (WeakDual ℝ (Ξ →ᵇ ℝ)) := embΞ '' PSet
  have hU_univ_conv : Convex ℝ≥0 (((↑) : ProbabilityMeasure U → Measure U) '' Set.univ) := by
    rintro _ ⟨μ₁, -, rfl⟩ _ ⟨μ₂, -, rfl⟩ a b _ _ hab
    have hab' : (a : ℝ≥0∞) + (b : ℝ≥0∞) = 1 := by exact_mod_cast hab
    refine ⟨ProbabilityMeasure.convexComb hab' μ₁ μ₂, mem_univ _, ?_⟩
    exact ProbabilityMeasure.toMeasure_convexComb hab' μ₁ μ₂
  have hXw_conv : Convex ℝ Xw := convex_image_toWeakDualBCF_of_convex_toMeasure hU_univ_conv
  have hYw_conv : Convex ℝ Yw := convex_image_toWeakDualBCF_of_convex_toMeasure hP_conv
  have hYw_comp : IsCompact Yw := hP_cl.isCompact.image continuous_toWeakDualBCF
  let sliceC : C(Ξ, C(U, ℝ)) := ContinuousMap.curry ⟨φ ∘ Prod.swap, hφ.comp continuous_swap⟩
  let sliceB (ξ : Ξ) : U →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact (sliceC ξ)
  have hsliceB_cont : Continuous sliceB :=
    (ContinuousMap.isometryEquivBoundedOfCompact U ℝ).continuous.comp sliceC.continuous
  let innerBCF (ℓ₁ : WeakDual ℝ (U →ᵇ ℝ)) : Ξ →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun ξ ↦ ℓ₁ (sliceB ξ), (WeakDual.toStrongDual ℓ₁).continuous.comp hsliceB_cont⟩
  let Kw (ℓ₁ : WeakDual ℝ (U →ᵇ ℝ)) (ℓ₂ : WeakDual ℝ (Ξ →ᵇ ℝ)) : ℝ := ℓ₂ (innerBCF ℓ₁)
  have hKw_match (μ : ProbabilityMeasure U) (P : ProbabilityMeasure Ξ) :
      Kw (embU μ) (embΞ P) = L μ P := (hfub_r μ P).symm
  have hKw_on_Xw (P : ProbabilityMeasure Ξ) :
      ∃ fP : U →ᵇ ℝ, ∀ ℓ₁ ∈ Xw, Kw ℓ₁ (embΞ P) = ℓ₁ fP := by
    let gP : C(U, ℝ) :=
      ⟨fun u ↦ ∫ ξ, φ (u, ξ) ∂(P : Measure Ξ),
        (continuous_integral_parametric hφ).comp (continuous_const.prodMk continuous_id)⟩
    refine ⟨BoundedContinuousFunction.mkOfCompact gP, ?_⟩
    rintro _ ⟨μ, -, rfl⟩; exact (hKw_match μ P).trans (hfub_l μ P)
  have hKw_cont_x : ∀ ℓ₂ ∈ Yw, ContinuousOn (fun ℓ₁ ↦ Kw ℓ₁ ℓ₂) Xw := by
    rintro _ ⟨P, -, rfl⟩; obtain ⟨fP, hfP⟩ := hKw_on_Xw P
    exact (WeakDual.eval_continuous fP).continuousOn.congr hfP
  have hKw_conv : ∀ ℓ₂ ∈ Yw, ConvexOn ℝ Xw (fun ℓ₁ ↦ Kw ℓ₁ ℓ₂) := by
    rintro _ ⟨P, -, rfl⟩; obtain ⟨fP, hfP⟩ := hKw_on_Xw P
    let lin₁ : WeakDual ℝ (U →ᵇ ℝ) →ₗ[ℝ] ℝ := ⟨⟨fun ℓ₁ ↦ ℓ₁ fP, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    refine ⟨hXw_conv, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
    change Kw (a • x₁ + b • x₂) (embΞ P) ≤ a • Kw x₁ (embΞ P) + b • Kw x₂ (embΞ P)
    rw [hfP _ (hXw_conv hx₁ hx₂ ha hb hab), hfP _ hx₁, hfP _ hx₂]
    exact (lin₁.convexOn hXw_conv).2 hx₁ hx₂ ha hb hab
  have hKw_conc (ℓ₁ : WeakDual ℝ (U →ᵇ ℝ)) : ConcaveOn ℝ Yw (fun ℓ₂ ↦ Kw ℓ₁ ℓ₂) :=
    (⟨⟨fun ℓ₂ ↦ ℓ₂ (innerBCF ℓ₁), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ :
      WeakDual ℝ (Ξ →ᵇ ℝ) →ₗ[ℝ] ℝ).concaveOn hYw_conv
  have hsion_ereal :
      (⨆ ℓ₂ ∈ Yw, ⨅ ℓ₁ ∈ Xw, (Kw ℓ₁ ℓ₂ : EReal)) =
        ⨅ ℓ₁ ∈ Xw, ⨆ ℓ₂ ∈ Yw, (Kw ℓ₁ ℓ₂ : EReal) :=
    Optimization.iSup_iInf_eq_iInf_iSup_of_convexOn_concaveOn
      (hP_ne'.image embΞ) hYw_conv hYw_comp hKw_cont_x hKw_conv
      (fun ℓ₁ _ ↦ (WeakDual.eval_continuous (innerBCF ℓ₁)).continuousOn) (fun ℓ₁ _ ↦ hKw_conc ℓ₁)
  have hL_joint_cont : Continuous (fun q : ProbabilityMeasure U × ProbabilityMeasure Ξ ↦
      L q.1 q.2) :=
    (continuous_prod_integral_parametric (g := fun r : Unit × U × Ξ ↦ φ (r.2.1, r.2.2))
      (hφ.comp continuous_snd)).comp
        (continuous_snd.prodMk (continuous_fst.prodMk (continuous_const (y := ()))))
  let vSup (μ : ProbabilityMeasure U) : ℝ := sSup ((fun P ↦ L μ P) '' PSet)
  let vInf (P : ProbabilityMeasure Ξ) : ℝ := sInf ((fun μ ↦ L μ P) '' Set.univ)
  have hvSup_cont : Continuous vSup :=
    continuous_paramSupVal_of_isContinuousMultifunction (hL_joint_cont.comp continuous_swap)
      (isContinuousMultifunction_const hP_ne' hP_cl)
  have : Nonempty (ProbabilityMeasure U) := ⟨δ₀⟩
  have hvInf_cont : Continuous vInf := continuous_sInf_univ_of_continuous hL_joint_cont
  obtain ⟨μStar, -, hμStar_min⟩ :=
    isCompact_univ.exists_isMinOn hPU_ne hvSup_cont.continuousOn
  obtain ⟨PStar, hPStar, hPStar_max⟩ :=
    hP_cl.isCompact.exists_isMaxOn hP_ne' hvInf_cont.continuousOn
  have hbdd_above (μ : ProbabilityMeasure U) : BddAbove ((fun P ↦ L μ P) '' PSet) :=
    (hP_cl.isCompact.image (hL_joint_cont.comp (continuous_const.prodMk continuous_id))).bddAbove
  have hbdd_below (P : ProbabilityMeasure Ξ) : BddBelow ((fun μ ↦ L μ P) '' Set.univ) :=
    (isCompact_univ.image (hL_joint_cont.comp (continuous_id.prodMk continuous_const))).bddBelow
  have hminimax_ereal :
      ((sInf (vSup '' Set.univ) : ℝ) : EReal) = ⨅ ℓ₁ ∈ Xw, ⨆ ℓ₂ ∈ Yw, (Kw ℓ₁ ℓ₂ : EReal) := by
    rw [ereal_sInf_eq_ciInf_image hPU_ne (isCompact_univ.image hvSup_cont).bddBelow,
      iInf_image]
    refine iInf_congr fun μ ↦ iInf_congr fun _ ↦ ?_
    rw [ereal_sSup_eq_ciSup_image hP_ne' (hbdd_above μ), iSup_image]
    exact iSup_congr fun P ↦ iSup_congr fun _ ↦ by rw [hKw_match μ P]
  have hmaximin_ereal :
      ((sSup (vInf '' PSet) : ℝ) : EReal) = ⨆ ℓ₂ ∈ Yw, ⨅ ℓ₁ ∈ Xw, (Kw ℓ₁ ℓ₂ : EReal) := by
    rw [ereal_sSup_eq_ciSup_image hP_ne' (hP_cl.isCompact.image hvInf_cont).bddAbove, iSup_image]
    refine iSup_congr fun P ↦ iSup_congr fun _ ↦ ?_
    rw [ereal_sInf_eq_ciInf_image hPU_ne (hbdd_below P), iInf_image]
    exact iInf_congr fun μ ↦ iInf_congr fun _ ↦ by rw [hKw_match μ P]
  have hpart2 : sInf (vSup '' Set.univ) = sSup (vInf '' PSet) :=
    EReal.coe_eq_coe_iff.mp (by rw [hminimax_ereal, hmaximin_ereal]; exact hsion_ereal.symm)
  have hsaddle : IsSaddlePointOn Set.univ PSet L μStar PStar :=
    ((isSaddlePointOn_iff_opt_and_minimax_eq_maximin
      (fun μ _ ↦ hbdd_above μ) (fun P _ ↦ hbdd_below P)).mpr
      ⟨mem_univ _, hPStar, hμStar_min, hPStar_max, hpart2⟩).2.2
  exact ⟨hpart1, hpart2, μStar, PStar, hPStar, hsaddle⟩

/-- **Convex pure-action probability-measure saddle-point theorem**: let $E$ be a real normed
space, $U_{\mathrm{Set}} \subseteq E$ be nonempty, compact, and convex, $\Xi$ be a nonempty compact
metrizable Borel space, $P_{\mathrm{Set}} \subseteq \mathcal{P}(\Xi)$ be nonempty, weakly closed,
and $\mathbb{R}_{\ge 0}$-convex in `MeasureTheory.Measure`, and $\varphi : E \times \Xi \to
\mathbb{R}$ be continuous on $U_{\mathrm{Set}} \times \Xi$ and convex on $U_{\mathrm{Set}}$ for each
$\xi \in \Xi$. For $L_{\mathrm{pure}}(u, P) = \int_\Xi \varphi(u, \xi)\,\mathrm{d}P$, strong minimax
equality holds and a pure saddle point $(u^*, P^*) \in U_{\mathrm{Set}} \times P_{\mathrm{Set}}$
exists. -/
theorem exists_saddlePoint_convex_pure_measure {E Ξ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace Ξ] [CompactSpace Ξ] [MetrizableSpace Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ]
    {USet : Set E} {PSet : Set (ProbabilityMeasure Ξ)} {φ : E × Ξ → ℝ}
    (hU_ne : USet.Nonempty) (hU_comp : IsCompact USet) (hU_conv : Convex ℝ USet)
    (hP_ne : PSet.Nonempty) (hP_cl : IsClosed PSet)
    (hP_conv : Convex ℝ≥0 (((↑) : ProbabilityMeasure Ξ → Measure Ξ) '' PSet))
    (hφ_cont : ContinuousOn φ (USet ×ˢ Set.univ))
    (hφ_conv : ∀ ξ : Ξ, ConvexOn ℝ USet (fun u ↦ φ (u, ξ))) :
    let Lpure : E → ProbabilityMeasure Ξ → ℝ := fun u P ↦ ∫ ξ, φ (u, ξ) ∂(P : Measure Ξ)
    sInf ((fun u ↦ sSup ((fun P ↦ Lpure u P) '' PSet)) '' USet) =
        sSup ((fun P ↦ sInf ((fun u ↦ Lpure u P) '' USet)) '' PSet) ∧
      (∃ uStar ∈ USet, ∃ PStar ∈ PSet, IsSaddlePointOn USet PSet Lpure uStar PStar) := by
  intro Lpure
  have : T2Space Ξ := by let _ := metrizableSpaceMetric Ξ; infer_instance
  have : CompactSpace USet := isCompact_iff_compactSpace.mp hU_comp
  have : Nonempty USet := hU_ne.to_subtype
  have : CompactSpace (ProbabilityMeasure Ξ) := compactSpace_probabilityMeasure Ξ
  let φSub : USet × Ξ → ℝ := fun p ↦ φ (p.1.1, p.2)
  have hφSub_cont : Continuous φSub :=
    hφ_cont.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      fun p ↦ ⟨p.1.2, mem_univ _⟩
  let _ : LocallyConvexSpace ℝ (WeakDual ℝ (Ξ →ᵇ ℝ)) := weakDual_locallyConvexSpace (Ξ →ᵇ ℝ)
  let embΞ : ProbabilityMeasure Ξ → WeakDual ℝ (Ξ →ᵇ ℝ) := ProbabilityMeasure.toWeakDualBCF
  let Yw : Set (WeakDual ℝ (Ξ →ᵇ ℝ)) := embΞ '' PSet
  have hYw_conv : Convex ℝ Yw := convex_image_toWeakDualBCF_of_convex_toMeasure hP_conv
  have hYw_comp : IsCompact Yw := hP_cl.isCompact.image continuous_toWeakDualBCF
  classical
  let sliceBCF (u : E) : Ξ →ᵇ ℝ :=
    if hu : u ∈ USet then
      BoundedContinuousFunction.mkOfCompact
        ⟨fun ξ ↦ φ (u, ξ),
          hφSub_cont.comp ((continuous_const (y := (⟨u, hu⟩ : USet))).prodMk continuous_id)⟩
    else 0
  let Kw (u : E) (ℓ : WeakDual ℝ (Ξ →ᵇ ℝ)) : ℝ := ℓ (sliceBCF u)
  have hKw_match (u : E) (hu : u ∈ USet) (P : ProbabilityMeasure Ξ) :
      Kw u (embΞ P) = Lpure u P := by
    dsimp only [Kw, sliceBCF]
    rw [dite_eq_left hu]
    rfl
  have hKw_conc (u : E) : ConcaveOn ℝ Yw (fun ℓ ↦ Kw u ℓ) :=
    (⟨⟨fun ℓ ↦ ℓ (sliceBCF u), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ :
      WeakDual ℝ (Ξ →ᵇ ℝ) →ₗ[ℝ] ℝ).concaveOn hYw_conv
  have hL_joint_sub : Continuous (fun q : ProbabilityMeasure Ξ × USet ↦ Lpure q.2.1 q.1) :=
    continuous_integral_parametric hφSub_cont
  have hL_slice_cont (P : ProbabilityMeasure Ξ) : ContinuousOn (fun u ↦ Lpure u P) USet := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hL_joint_sub.comp ((continuous_const (y := P)).prodMk continuous_id)
  have hKw_cont_x : ∀ ℓ ∈ Yw, ContinuousOn (fun u ↦ Kw u ℓ) USet := by
    rintro _ ⟨P, -, rfl⟩
    exact (hL_slice_cont P).congr fun u hu ↦ hKw_match u hu P
  have hKw_conv : ∀ ℓ ∈ Yw, ConvexOn ℝ USet (fun u ↦ Kw u ℓ) := by
    rintro _ ⟨P, -, rfl⟩
    have hconv_L : ConvexOn ℝ USet (fun u ↦ Lpure u P) :=
      integral_convexOn_of_integrand_ae hU_conv (Eventually.of_forall hφ_conv) fun u hu ↦
        (BoundedContinuousFunction.mkOfCompact
          ⟨fun ξ ↦ φ (u, ξ), hφSub_cont.comp
            ((continuous_const (y := (⟨u, hu⟩ : USet))).prodMk continuous_id)⟩).integrable _
    refine ⟨hU_conv, fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ ?_⟩
    change Kw (a • u₁ + b • u₂) (embΞ P) ≤ a • Kw u₁ (embΞ P) + b • Kw u₂ (embΞ P)
    rw [hKw_match _ (hU_conv hu₁ hu₂ ha hb hab) P, hKw_match _ hu₁ P, hKw_match _ hu₂ P]
    exact hconv_L.2 hu₁ hu₂ ha hb hab
  have hsion_ereal :
      (⨆ ℓ ∈ Yw, ⨅ u ∈ USet, (Kw u ℓ : EReal)) = ⨅ u ∈ USet, ⨆ ℓ ∈ Yw, (Kw u ℓ : EReal) :=
    Optimization.iSup_iInf_eq_iInf_iSup_of_convexOn_concaveOn
      (hP_ne.image embΞ) hYw_conv hYw_comp hKw_cont_x hKw_conv
      (fun u _ ↦ (WeakDual.eval_continuous (sliceBCF u)).continuousOn) (fun u _ ↦ hKw_conc u)
  have hvSup_contOn : ContinuousOn (fun u : E ↦ sSup ((fun P ↦ Lpure u P) '' PSet)) USet :=
    continuousOn_iff_continuous_domRestrict.mpr
      (continuous_paramSupVal_of_isContinuousMultifunction hL_joint_sub
        (isContinuousMultifunction_const hP_ne hP_cl))
  have hvInf_cont : Continuous (fun P ↦ sInf ((fun u ↦ Lpure u P) '' USet)) :=
    (continuous_sInf_univ_of_continuous (hL_joint_sub.comp continuous_swap)).congr fun P ↦ by
      congr 1; ext val; simp
  obtain ⟨uStar, huStar, huStar_min⟩ := hU_comp.exists_isMinOn hU_ne hvSup_contOn
  obtain ⟨PStar, hPStar, hPStar_max⟩ :=
    hP_cl.isCompact.exists_isMaxOn hP_ne hvInf_cont.continuousOn
  have hbdd_above (u : E) (hu : u ∈ USet) : BddAbove ((fun P ↦ Lpure u P) '' PSet) :=
    (hP_cl.isCompact.image (hL_joint_sub.comp
      (continuous_id.prodMk (continuous_const (y := (⟨u, hu⟩ : USet)))))).bddAbove
  have hbdd_below (P : ProbabilityMeasure Ξ) : BddBelow ((fun u ↦ Lpure u P) '' USet) :=
    (hU_comp.image_of_continuousOn (hL_slice_cont P)).bddBelow
  have hminimax_ereal :
      ((sInf ((fun u ↦ sSup ((fun P ↦ Lpure u P) '' PSet)) '' USet) : ℝ) : EReal) =
        ⨅ u ∈ USet, ⨆ ℓ ∈ Yw, (Kw u ℓ : EReal) := by
    rw [ereal_sInf_eq_ciInf_image hU_ne (hU_comp.image_of_continuousOn hvSup_contOn).bddBelow]
    refine iInf_congr fun u ↦ iInf_congr fun hu ↦ ?_
    rw [ereal_sSup_eq_ciSup_image hP_ne (hbdd_above u hu), iSup_image]
    exact iSup_congr fun P ↦ iSup_congr fun _ ↦ by rw [hKw_match u hu P]
  have hmaximin_ereal :
      ((sSup ((fun P ↦ sInf ((fun u ↦ Lpure u P) '' USet)) '' PSet) : ℝ) : EReal) =
        ⨆ ℓ ∈ Yw, ⨅ u ∈ USet, (Kw u ℓ : EReal) := by
    rw [ereal_sSup_eq_ciSup_image hP_ne (hP_cl.isCompact.image hvInf_cont).bddAbove, iSup_image]
    refine iSup_congr fun P ↦ iSup_congr fun _ ↦ ?_
    rw [ereal_sInf_eq_ciInf_image hU_ne (hbdd_below P)]
    exact iInf_congr fun u ↦ iInf_congr fun hu ↦ by rw [hKw_match u hu P]
  have hval_eq :
      sInf ((fun u ↦ sSup ((fun P ↦ Lpure u P) '' PSet)) '' USet) =
        sSup ((fun P ↦ sInf ((fun u ↦ Lpure u P) '' USet)) '' PSet) :=
    EReal.coe_eq_coe_iff.mp (by rw [hminimax_ereal, hmaximin_ereal]; exact hsion_ereal.symm)
  have hsaddle : IsSaddlePointOn USet PSet Lpure uStar PStar :=
    ((isSaddlePointOn_iff_opt_and_minimax_eq_maximin
      hbdd_above (fun P _ ↦ hbdd_below P)).mpr
      ⟨huStar, hPStar, huStar_min, hPStar_max, hval_eq⟩).2.2
  exact ⟨hval_eq, uStar, huStar, PStar, hPStar, hsaddle⟩

end MinimaxSaddlePoints

end Papers.arxiv_2406_05648
