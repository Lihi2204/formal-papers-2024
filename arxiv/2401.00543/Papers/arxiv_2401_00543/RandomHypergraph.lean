module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christos Pelekis, "A binomial random
   multigraph", arXiv:2401.00543 (v1), https://arxiv.org/abs/2401.00543. Original paper copyright
   (c) 2023 Christos Pelekis, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00543.Shadow
public import PaperLib.Combinatorics.RandomHypergraph.Binomial
public import PaperLib.Combinatorics.SimpleGraph.Threshold
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic
public import Mathlib.Probability.Distributions.Binomial
public import TauCeti.Probability.Distributions.Hypergeometric.Basic

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.Probability.Distributions.Hypergeometric.Sampling
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Random Hypergraph Models, Simple-Graph Bridges, Thresholds, and Conjecture 1

This module formalizes the bridge between Pelekis's random multigraph model `G(n, p; ℋ)` and
standard random graph and hypergraph models from Sections 1.1–1.3 of Christos Pelekis,
*A binomial random multigraph* (`arXiv:2401.00543v1`):

- **Random `k`-uniform hypergraphs** via `TauCeti.UniformHypergraph k (Fin n)`:
  the binomial random `k`-uniform hypergraph law `ℍ_{n,q;k}`, using
  `TauCeti.UniformHypergraph.binomialRandomMeasure` from
  `PaperLib.Combinatorics.RandomHypergraph.Binomial` directly, the uniform `m`-edge
  `k`-uniform hypergraph law `ℍ_{n,m;k}` (`UniformHypergraph.uniformLaw`), their embeddings into
  `HypergraphM n` (`UniformHypergraph.toHypergraphM`), and the compound random multigraph laws
  `binomialRandomHypergraphMultigraph` (`G(n, p; ℍ_{n,q;k})`) and
  `uniformRandomHypergraphMultigraph` (`G(n, p; ℍ_{n,m;k})`).
- **Simple-graph bridges** (Section 1.2):
  `G(n, p; binom([n], 2)) = G(Fin n, p).map Multigraph.ofSimpleGraph`, pushing forward under
  `Multigraph.toSimpleGraph` to Mathlib's `G(Fin n, p)`, and `G(n, 1; ℍ_{n,m;2})` pushing forward
  under `Multigraph.toSimpleGraph` to `SimpleGraph.uniformRandom (Fin n) m`.
- **Threshold functions & Conjecture 1** (Section 1.3):
  `HasThreshold`, `HasRandomHypergraphThreshold` (Definitions 1 & 2), and
  `BollobasThomasonMultigraphConjecture` (Conjecture `\label{Bollobas_thomason}`).

## Main declarations

- `UniformHypergraph.toHypergraphM`, `UniformHypergraph.uniformLaw`,
  `UniformHypergraph.uniformLaw_map_card_inter`, `UniformHypergraph.uniformLaw_real_mem`,
  `HypergraphM.binomialRandomHypergraphMultigraph`,
  `HypergraphM.uniformRandomHypergraphMultigraph`.
- `HypergraphM.binomialMultigraph_completeUniform_two_eq_map_ofSimpleGraph`,
  `HypergraphM.map_toSimpleGraph_binomialMultigraph_completeUniform_two`,
  `HypergraphM.map_toSimpleGraph_uniformRandomHypergraphMultigraph_one_two`.
- `HasThreshold`, `HasRandomHypergraphThreshold`, `BollobasThomasonMultigraphConjecture`.

## Source correspondence

- `main.tex` (`arXiv:2401.00543v1`):
  - Section 1.1–1.2: `TauCeti.UniformHypergraph.binomialRandomMeasure`
    (`PaperLib.Combinatorics.RandomHypergraph.Binomial`), `UniformHypergraph.uniformLaw`,
    `HypergraphM.binomialRandomHypergraphMultigraph`,
    `HypergraphM.uniformRandomHypergraphMultigraph`,
    `HypergraphM.binomialMultigraph_completeUniform_two_eq_map_ofSimpleGraph`,
    `HypergraphM.map_toSimpleGraph_binomialMultigraph_completeUniform_two`,
    `HypergraphM.map_toSimpleGraph_uniformRandomHypergraphMultigraph_one_two`.
  - Section 1.3 (Definitions 1 & 2, Conjecture `\label{Bollobas_thomason}`):
    `HasThreshold`, `HasRandomHypergraphThreshold`, `BollobasThomasonMultigraphConjecture`.

## Formalization notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal unitInterval ProbabilityTheory

namespace Papers.arxiv_2401_00543

/-- File-local `Fintype` instance on `TauCeti.UniformHypergraph k (Fin n)`. -/
noncomputable local instance instFintypeUniformHypergraph (k n : ℕ) :
    Fintype (TauCeti.UniformHypergraph k (Fin n)) :=
  Fintype.ofInjective TauCeti.UniformHypergraph.edges
    (fun _ _ h ↦ TauCeti.UniformHypergraph.ext h)

local instance instDiscreteMeasurableSpaceUniformHypergraph (k n : ℕ) :
    DiscreteMeasurableSpace (TauCeti.UniformHypergraph k (Fin n)) :=
  MeasurableSingletonClass.toDiscreteMeasurableSpace

/-! ### 1. Embedding `TauCeti.UniformHypergraph` and random hypergraph laws -/

section UniformHypergraphs

/-- Embed a `k`-uniform hypergraph `H : TauCeti.UniformHypergraph k (Fin n)` with `2 ≤ k`
into `HypergraphM n` as a simple `k`-uniform multi-hypergraph. -/
def UniformHypergraph.toHypergraphM {n k : ℕ} (hk : 2 ≤ k)
    (H : TauCeti.UniformHypergraph k (Fin n)) : HypergraphM n :=
  HypergraphM.ofFinset H.edges (fun F hF ↦ by rw [H.edge_card F hF]; exact hk)

/-- Definitional unfolding of `UniformHypergraph.toHypergraphM`. -/
lemma UniformHypergraph.toHypergraphM_def {n k : ℕ} (hk : 2 ≤ k)
    (H : TauCeti.UniformHypergraph k (Fin n)) :
    UniformHypergraph.toHypergraphM hk H =
      HypergraphM.ofFinset H.edges (fun F hF ↦ by rw [H.edge_card F hF]; exact hk) := rfl

/-- `UniformHypergraph.toHypergraphM` has edges `H.edges.val`. -/
@[simp] lemma UniformHypergraph.toHypergraphM_edges {n k : ℕ} (hk : 2 ≤ k)
    (H : TauCeti.UniformHypergraph k (Fin n)) :
    (UniformHypergraph.toHypergraphM hk H).edges = H.edges.val := rfl

/-- `UniformHypergraph.toHypergraphM` has cardinality `#H.edges`. -/
@[simp] lemma UniformHypergraph.card_toHypergraphM {n k : ℕ} (hk : 2 ≤ k)
    (H : TauCeti.UniformHypergraph k (Fin n)) :
    (UniformHypergraph.toHypergraphM hk H).card = H.edges.card := rfl

/-- `UniformHypergraph.toHypergraphM` is `k`-uniform. -/
lemma UniformHypergraph.isUniform_toHypergraphM {n k : ℕ} (hk : 2 ≤ k)
    (H : TauCeti.UniformHypergraph k (Fin n)) :
    (UniformHypergraph.toHypergraphM hk H).IsUniform k :=
  fun F hF ↦ H.edge_card F hF

/-- `UniformHypergraph.toHypergraphM` is simple. -/
lemma UniformHypergraph.isSimple_toHypergraphM {n k : ℕ} (hk : 2 ≤ k)
    (H : TauCeti.UniformHypergraph k (Fin n)) :
    (UniformHypergraph.toHypergraphM hk H).IsSimple :=
  H.edges.nodup

/-- `UniformHypergraph.toHypergraphM` is injective. -/
lemma UniformHypergraph.toHypergraphM_injective {n k : ℕ} (hk : 2 ≤ k) :
    Function.Injective (UniformHypergraph.toHypergraphM (n := n) hk) := by
  intro H₁ H₂ h
  apply TauCeti.UniformHypergraph.ext
  exact Finset.val_injective (congrArg HypergraphM.edges h)

/-- Convert a subset `E` of `k`-element subsets of `Fin n` to
`TauCeti.UniformHypergraph k (Fin n)`. -/
def uniformHypergraphOfSubset {n k : ℕ} (E : Finset (Finset (Fin n)))
    (hE : E ⊆ (Finset.univ : Finset (Fin n)).powersetCard k) :
    TauCeti.UniformHypergraph k (Fin n) where
  edges := E
  edge_card := fun _ hF ↦ (Finset.mem_powersetCard.mp (hE hF)).2

private lemma uniformHypergraphOfSubset_edges {n k : ℕ} (E : Finset (Finset (Fin n)))
    (hE : E ⊆ (Finset.univ : Finset (Fin n)).powersetCard k) :
    (uniformHypergraphOfSubset E hE).edges = E := rfl

/-- The **uniform `m`-edge `k`-uniform random hypergraph** `ℍ_{n,m;k}` on
`TauCeti.UniformHypergraph k (Fin n)`, defined as the uniform probability measure supported on
`{H | H.edges.card = m}`. -/
noncomputable def UniformHypergraph.uniformLaw (n k m : ℕ) :
    Measure (TauCeti.UniformHypergraph k (Fin n)) :=
  ProbabilityTheory.uniformOn {H : TauCeti.UniformHypergraph k (Fin n) | H.edges.card = m}

/-- Definitional unfolding of `UniformHypergraph.uniformLaw`. -/
lemma UniformHypergraph.uniformLaw_def (n k m : ℕ) :
    UniformHypergraph.uniformLaw n k m =
      ProbabilityTheory.uniformOn
        {H : TauCeti.UniformHypergraph k (Fin n) | H.edges.card = m} := rfl

/-- `UniformHypergraph.uniformLaw n k m` is always a finite measure. -/
instance isFiniteMeasure_uniformLaw (n k m : ℕ) :
    IsFiniteMeasure (UniformHypergraph.uniformLaw n k m) := by
  unfold UniformHypergraph.uniformLaw
  infer_instance

/-- Whenever `m ≤ n.choose k`, `UniformHypergraph.uniformLaw n k m` is a probability measure. -/
lemma isProbabilityMeasure_uniformLaw {n k m : ℕ} (hm : m ≤ n.choose k) :
    IsProbabilityMeasure (UniformHypergraph.uniformLaw n k m) := by
  classical
  have hfin : {H : TauCeti.UniformHypergraph k (Fin n) | H.edges.card = m}.Finite :=
    Set.toFinite _
  obtain ⟨E, hE⟩ := Finset.exists_subset_card_eq (by
    simpa using hm : m ≤ ((Finset.univ : Finset (Fin n)).powersetCard k).card)
  have hne : {H : TauCeti.UniformHypergraph k (Fin n) | H.edges.card = m}.Nonempty :=
    ⟨uniformHypergraphOfSubset E hE.1, hE.2⟩
  exact ProbabilityTheory.isProbabilityMeasure_uniformOn hfin hne

/-- Discrete measurable space on `Finset (Finset (Fin n))`. -/
local instance instMeasurableSpaceFinsetFinset (n : ℕ) :
    MeasurableSpace (Finset (Finset (Fin n))) := ⊤

local instance instDiscreteMeasurableSpaceFinsetFinset (n : ℕ) :
    DiscreteMeasurableSpace (Finset (Finset (Fin n))) :=
  ⟨fun _ ↦ trivial⟩

/-- Pushing `UniformHypergraph.uniformLaw n k m` forward along `.edges` yields the uniform
`m`-subset measure on `((Finset.univ : Finset (Fin n)).powersetCard k).powersetCard m`. -/
lemma UniformHypergraph.map_edges_uniformLaw (n k m : ℕ) :
    (UniformHypergraph.uniformLaw n k m).map TauCeti.UniformHypergraph.edges =
      ProbabilityTheory.uniformOn
        ((((Finset.univ : Finset (Fin n)).powersetCard k).powersetCard m :
          Finset (Finset (Finset (Fin n)))) : Set (Finset (Finset (Fin n)))) := by
  classical
  let s : Set (TauCeti.UniformHypergraph k (Fin n)) := {H | H.edges.card = m}
  let t : Set (Finset (Finset (Fin n))) :=
    ((((Finset.univ : Finset (Fin n)).powersetCard k).powersetCard m :
      Finset (Finset (Finset (Fin n)))) : Set _)
  have hbij : Set.BijOn TauCeti.UniformHypergraph.edges s t := by
    refine ⟨fun H hH ↦ ?_, fun H₁ _ H₂ _ h ↦ TauCeti.UniformHypergraph.ext h, fun E hE ↦ ?_⟩
    · rw [Finset.mem_coe, Finset.mem_powersetCard]
      exact ⟨H.edges_subset_powersetCard, hH⟩
    · rw [Finset.mem_coe, Finset.mem_powersetCard] at hE
      exact ⟨uniformHypergraphOfSubset E hE.1, hE.2, rfl⟩
  exact hbij.map_uniformOn

/-- Under `UniformHypergraph.uniformLaw n k m`, the number of edges falling in any subset
`T ⊆ binom([n], k)` has the hypergeometric law `Hyp(n.choose k, T.card, m)`. -/
lemma UniformHypergraph.uniformLaw_map_card_inter (n k m : ℕ)
    (T : Finset (Finset (Fin n))) (hT : T ⊆ (Finset.univ : Finset (Fin n)).powersetCard k) :
    (UniformHypergraph.uniformLaw n k m).map (fun H ↦ (H.edges ∩ T).card) =
      TauCeti.Probability.hypergeometricMeasure (n.choose k) T.card m := by
  classical
  let U : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k
  have hmap1 := UniformHypergraph.map_edges_uniformLaw n k m
  have hmap2 := Finset.map_card_inter_uniformOn_powersetCard U T m
  have hcomp : (fun H : TauCeti.UniformHypergraph k (Fin n) ↦ (H.edges ∩ T).card) =
      (fun E : Finset (Finset (Fin n)) ↦ (E ∩ T).card) ∘ TauCeti.UniformHypergraph.edges := rfl
  rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hmap1, hmap2,
    Finset.inter_eq_right.mpr hT]
  simp [U]

/-- Under `UniformHypergraph.uniformLaw n k m` (for `m ≤ n.choose k`), the probability that a fixed
`F` with `F.card = k` belongs to `H` is `m / n.choose k`. -/
lemma UniformHypergraph.uniformLaw_real_mem {n k m : ℕ} (hm : m ≤ n.choose k)
    {F : Finset (Fin n)} (hF : F.card = k) :
    (UniformHypergraph.uniformLaw n k m).real {H | F ∈ H.edges} =
      (m : ℝ) / (n.choose k : ℝ) := by
  classical
  have hFU : F ∈ (Finset.univ : Finset (Fin n)).powersetCard k :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hF⟩
  have hT : ({F} : Finset (Finset (Fin n))) ⊆ (Finset.univ : Finset (Fin n)).powersetCard k :=
    Finset.singleton_subset_iff.mpr hFU
  have hlaw := UniformHypergraph.uniformLaw_map_card_inter n k m {F} hT
  have hpre : (fun H : TauCeti.UniformHypergraph k (Fin n) ↦ (H.edges ∩ {F}).card) ⁻¹' {1} =
      {H | F ∈ H.edges} := by
    ext H
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    by_cases hmem : F ∈ H.edges <;> simp [hmem]
  have hmeas : (UniformHypergraph.uniformLaw n k m).real {H | F ∈ H.edges} =
      (TauCeti.Probability.hypergeometricMeasure (n.choose k) 1 m).real {1} := by
    rw [← hpre, measureReal_def,
      ← Measure.map_apply Measurable.of_discrete (measurableSet_singleton 1), hlaw,
      Finset.card_singleton, measureReal_def]
  rw [hmeas]
  have hpos : 0 < n.choose k := by
    have hc : 0 < ((Finset.univ : Finset (Fin n)).powersetCard k).card :=
      Finset.card_pos.mpr ⟨F, hFU⟩
    simpa using hc
  rw [TauCeti.Probability.hypergeometricMeasure_real_singleton (by omega)]
  by_cases hm1 : 1 ≤ m
  · simp only [hm1, ↓reduceIte, Nat.choose_self, Nat.cast_one, one_mul]
    have hnat : n.choose k * (n.choose k - 1).choose (m - 1) = (n.choose k).choose m * m := by
      have h := Nat.add_one_mul_choose_eq (n.choose k - 1) (m - 1)
      rwa [Nat.sub_add_cancel hpos, Nat.sub_add_cancel hm1] at h
    have hne1 : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
    have hne2 : ((n.choose k).choose m : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hm).ne'
    have hreal : (n.choose k : ℝ) * ((n.choose k - 1).choose (m - 1) : ℝ) =
        ((n.choose k).choose m : ℝ) * (m : ℝ) := by
      exact_mod_cast hnat
    field_simp
    linarith
  · have hm0 : m = 0 := by omega
    subst hm0
    simp

end UniformHypergraphs

/-! ### 2. Compound random multigraphs `G(n, p; ℍ_{n,q;k})` and `G(n, p; ℍ_{n,m;k})` -/

section CompoundModels

namespace HypergraphM

/-- The compound binomial random multigraph `G(n, p; ℍ_{n,q;k})` (`2 ≤ k`): first sample
`H ~ ℍ_{n,q;k}` (`TauCeti.UniformHypergraph.binomialRandomMeasure k (Fin n) q`), then
`G ~ G(n, p; H)`. -/
noncomputable def binomialRandomHypergraphMultigraph (n k : ℕ) (hk : 2 ≤ k) (p q : I) :
    Measure (Multigraph n) :=
  (TauCeti.UniformHypergraph.binomialRandomMeasure k (Fin n) q).bind
    (fun H ↦ binomialMultigraph p (UniformHypergraph.toHypergraphM hk H))

/-- Definitional unfolding of `binomialRandomHypergraphMultigraph`. -/
lemma binomialRandomHypergraphMultigraph_def (n k : ℕ) (hk : 2 ≤ k) (p q : I) :
    binomialRandomHypergraphMultigraph n k hk p q =
      (TauCeti.UniformHypergraph.binomialRandomMeasure k (Fin n) q).bind
        (fun H ↦ binomialMultigraph p (UniformHypergraph.toHypergraphM hk H)) := rfl

/-- `binomialRandomHypergraphMultigraph n k hk p q` is a probability measure. -/
instance isProbabilityMeasure_binomialRandomHypergraphMultigraph (n k : ℕ) (hk : 2 ≤ k)
    (p q : I) : IsProbabilityMeasure (binomialRandomHypergraphMultigraph n k hk p q) := by
  unfold binomialRandomHypergraphMultigraph
  exact isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
    (ae_of_all _ fun _ ↦ inferInstance)

/-- Event probability formula for `binomialRandomHypergraphMultigraph n k hk p q`. -/
lemma binomialRandomHypergraphMultigraph_real_apply (n k : ℕ) (hk : 2 ≤ k) (p q : I)
    [Fintype (TauCeti.UniformHypergraph k (Fin n))] (P : Set (Multigraph n)) :
    (binomialRandomHypergraphMultigraph n k hk p q).real P =
      ∑ H : TauCeti.UniformHypergraph k (Fin n),
        (TauCeti.UniformHypergraph.binomialRandomMeasure k (Fin n) q).real {H} *
          (binomialMultigraph p (UniformHypergraph.toHypergraphM hk H)).real P := by
  rw [binomialRandomHypergraphMultigraph_def, measureReal_def,
    Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
    lintegral_fintype, ENNReal.toReal_sum (fun H _ ↦
      ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
  refine Finset.sum_congr rfl fun H _ ↦ ?_
  rw [ENNReal.toReal_mul, measureReal_def, measureReal_def]
  ring

/-- The compound uniform-hypergraph random multigraph `G(n, p; ℍ_{n,m;k})` (`2 ≤ k`): first
sample `H ~ ℍ_{n,m;k}` (`UniformHypergraph.uniformLaw n k m`), then `G ~ G(n, p; H)`. -/
noncomputable def uniformRandomHypergraphMultigraph (n k : ℕ) (hk : 2 ≤ k) (p : I) (m : ℕ) :
    Measure (Multigraph n) :=
  (UniformHypergraph.uniformLaw n k m).bind
    (fun H ↦ binomialMultigraph p (UniformHypergraph.toHypergraphM hk H))

/-- Definitional unfolding of `uniformRandomHypergraphMultigraph`. -/
lemma uniformRandomHypergraphMultigraph_def (n k : ℕ) (hk : 2 ≤ k) (p : I) (m : ℕ) :
    uniformRandomHypergraphMultigraph n k hk p m =
      (UniformHypergraph.uniformLaw n k m).bind
        (fun H ↦ binomialMultigraph p (UniformHypergraph.toHypergraphM hk H)) := rfl

/-- `uniformRandomHypergraphMultigraph n k hk p m` is a probability measure when
`m ≤ n.choose k`. -/
lemma isProbabilityMeasure_uniformRandomHypergraphMultigraph {n k m : ℕ} (hk : 2 ≤ k)
    (p : I) (hm : m ≤ n.choose k) :
    IsProbabilityMeasure (uniformRandomHypergraphMultigraph n k hk p m) := by
  have := isProbabilityMeasure_uniformLaw hm
  unfold uniformRandomHypergraphMultigraph
  exact isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
    (ae_of_all _ fun _ ↦ inferInstance)

/-- Event probability formula for `uniformRandomHypergraphMultigraph n k hk p m`. -/
lemma uniformRandomHypergraphMultigraph_real_apply (n k : ℕ) (hk : 2 ≤ k) (p : I) (m : ℕ)
    [Fintype (TauCeti.UniformHypergraph k (Fin n))] (P : Set (Multigraph n)) :
    (uniformRandomHypergraphMultigraph n k hk p m).real P =
      ∑ H : TauCeti.UniformHypergraph k (Fin n),
        (UniformHypergraph.uniformLaw n k m).real {H} *
          (binomialMultigraph p (UniformHypergraph.toHypergraphM hk H)).real P := by
  rw [uniformRandomHypergraphMultigraph_def, measureReal_def,
    Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
    lintegral_fintype, ENNReal.toReal_sum (fun H _ ↦
      ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
  refine Finset.sum_congr rfl fun H _ ↦ ?_
  rw [ENNReal.toReal_mul, measureReal_def, measureReal_def]
  ring

end HypergraphM

end CompoundModels

/-! ### 3. Bridges to Erdős–Rényi random graphs `G(n, p)` and `G(n, m)` -/

section RandomGraphBridges

open HypergraphM unitInterval

local instance instDiscreteMeasurableSpaceSimpleGraphFin (n : ℕ) :
    DiscreteMeasurableSpace (SimpleGraph (Fin n)) :=
  MeasurableSingletonClass.toDiscreteMeasurableSpace

private lemma multigraphConv_pairTrialLaw_singleton {n : ℕ} (p : I) (e₀ : EdgePair n)
    (μ : Measure (Multigraph n)) (G : Multigraph n) :
    multigraphConv (pairTrialLaw p e₀) μ {G} =
      ENNReal.ofReal (1 - (p : ℝ)) * μ {G} +
        if 1 ≤ G e₀ then ENNReal.ofReal (p : ℝ) * μ {G - Multigraph.singleEdge e₀} else 0 := by
  rw [multigraphConv_def, pairTrialLaw_def, Measure.add_prod,
    Measure.prod_smul_left, Measure.prod_smul_left,
    Measure.dirac_prod, Measure.dirac_prod, Measure.map_add _ _ Measurable.of_discrete,
    Measure.map_smul _ Measurable.of_discrete.aemeasurable,
    Measure.map_smul _ Measurable.of_discrete.aemeasurable,
    add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton G),
    Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton G),
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  have h1 :
      Prod.mk (Multigraph.empty n) ⁻¹' ((fun x : Multigraph n × Multigraph n ↦ x.1 + x.2) ⁻¹' {G}) =
        {G} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by ext e; simpa using congrFun h e, fun h ↦ by subst h; ext e; simp⟩
  have h2 :
      Prod.mk (Multigraph.singleEdge e₀) ⁻¹'
          ((fun x : Multigraph n × Multigraph n ↦ x.1 + x.2) ⁻¹' {G}) =
        if 1 ≤ G e₀ then {G - Multigraph.singleEdge e₀} else ∅ := by
    split_ifs with hG
    · ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro hy; subst hy; ext e; simp
      · intro hy; subst hy; ext e
        by_cases he : e = e₀
        · subst he
          simp only [Pi.add_apply, Multigraph.singleEdge_apply, ↓reduceIte, Pi.sub_apply]
          omega
        · simp [he]
    · ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro hy
      have h0 : (Multigraph.singleEdge e₀ + y) e₀ = G e₀ := congrFun hy e₀
      simp only [Pi.add_apply, Multigraph.singleEdge_apply, ↓reduceIte] at h0
      omega
  rw [h1, h2]
  split_ifs with hG
  · rfl
  · simp

private def SimpleOnList {n : ℕ} (L : List (EdgePair n)) (G : Multigraph n) : Prop :=
  ∀ e : EdgePair n, (e ∈ L → G e ≤ 1) ∧ (e ∉ L → G e = 0)

private local instance instDecidableSimpleOnList {n : ℕ} (L : List (EdgePair n))
    (G : Multigraph n) :
    Decidable (SimpleOnList L G) := by
  unfold SimpleOnList
  infer_instance

private lemma binomialMultigraph_ofEdgePairList_nodup_singleton {n : ℕ} (p : I)
    (L : List (EdgePair n)) (hL : L.Nodup) (G : Multigraph n) :
    binomialMultigraph p (ofEdgePairList L) {G} =
      if SimpleOnList L G then
        ∏ e ∈ L.toFinset, if G e = 1 then ENNReal.ofReal (p : ℝ) else ENNReal.ofReal (1 - (p : ℝ))
      else 0 := by
  classical
  induction L generalizing G with
  | nil =>
    have hemp : ofEdgePairList ([] : List (EdgePair n)) = HypergraphM.empty n := by
      ext H; simp [ofEdgePairList_edges]
    rw [hemp, binomialMultigraph_empty, Measure.dirac_apply' _ (MeasurableSet.singleton G),
      Set.indicator, Pi.one_apply]
    by_cases hG : G = Multigraph.empty n
    · subst hG
      have hcond : SimpleOnList ([] : List (EdgePair n)) (Multigraph.empty n) :=
        fun e ↦ ⟨fun h ↦ by simp at h, fun _ ↦ rfl⟩
      simp [hcond]
    · have hnot : ¬ SimpleOnList ([] : List (EdgePair n)) G := by
        intro hall; apply hG; ext e; exact (hall e).2 (by simp)
      have hnot' : ¬ Multigraph.empty n = G := fun hc ↦ hG hc.symm
      simp [Set.mem_singleton_iff, hnot', hnot]
  | cons e₀ L ih =>
    rw [List.nodup_cons] at hL
    have he₀L : e₀ ∉ L := hL.1
    have hfinset : (e₀ :: L).toFinset = insert e₀ L.toFinset := by simp
    have hnotmem : e₀ ∉ L.toFinset := by simpa using he₀L
    have := isProbabilityMeasure_binomialMultigraph p (ofEdgePairList L)
    rw [binomialMultigraph_ofEdgePairList_cons, multigraphConv_pairTrialLaw_singleton,
      ih hL.2 G, ih hL.2 (G - Multigraph.singleEdge e₀)]
    by_cases hcond : SimpleOnList (e₀ :: L) G
    · have h0le : G e₀ ≤ 1 := (hcond e₀).1 (by simp)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h0le with h0 | h1
      · have hcondL : SimpleOnList L G := by
          intro e
          refine ⟨fun he ↦ (hcond e).1 (by simp [he]), fun he ↦ ?_⟩
          rcases eq_or_ne e e₀ with rfl | hne
          · exact h0
          · exact (hcond e).2 (by simp [hne, he])
        simp only [hcond, hcondL, ↓reduceIte, hfinset, Finset.prod_insert hnotmem, h0]
        simp
      · have hcond_not : ¬ SimpleOnList L G := by
          intro h; have := (h e₀).2 he₀L; omega
        have hcond_sub : SimpleOnList L (G - Multigraph.singleEdge e₀) := by
          intro e
          constructor
          · intro he
            have hne : e ≠ e₀ := fun hc ↦ he₀L (hc ▸ he)
            simpa [Pi.sub_apply, hne] using (hcond e).1 (by simp [he])
          · intro he
            rcases eq_or_ne e e₀ with rfl | hne
            · simp [Pi.sub_apply, h1]
            · simpa [Pi.sub_apply, hne] using (hcond e).2 (by simp [hne, he])
        simp only [hcond, hcond_not, hcond_sub, ↓reduceIte, mul_zero, zero_add,
          hfinset, Finset.prod_insert hnotmem, h1]
        refine congrArg (ENNReal.ofReal (p : ℝ) * ·) (Finset.prod_congr rfl fun e he ↦ ?_)
        have hne : e ≠ e₀ := fun hc ↦ hnotmem (hc ▸ he)
        simp [Pi.sub_apply, hne]
    · have hcondL : ¬ SimpleOnList L G := by
        intro h
        apply hcond
        intro e
        refine ⟨fun he ↦ ?_, fun he ↦ (h e).2 (fun hc ↦ he (by simp [hc]))⟩
        rcases List.mem_cons.mp he with rfl | heL
        · simp [(h e).2 he₀L]
        · exact (h e).1 heL
      simp only [hcond, hcondL, ↓reduceIte, mul_zero, zero_add]
      split_ifs with h1 hsub
      · exfalso
        apply hcond
        intro e
        rcases eq_or_ne e e₀ with rfl | hne
        · have hsub0 := (hsub e).2 he₀L
          simp only [Pi.sub_apply, Multigraph.singleEdge_apply, ↓reduceIte] at hsub0
          exact ⟨fun _ ↦ by omega, fun hn ↦ (hn (by simp)).elim⟩
        · refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
          · have heL : e ∈ L := (List.mem_cons.mp he).resolve_left hne
            simpa [Pi.sub_apply, hne] using (hsub e).1 heL
          · have heL : e ∉ L := fun hc ↦ he (by simp [hc])
            simpa [Pi.sub_apply, hne] using (hsub e).2 heL
      · simp
      · rfl

private lemma ofFinset_powersetCard_two_eq_ofEdgePairList {n : ℕ}
    (E : Finset (Finset (Fin n))) (hE : E ⊆ (Finset.univ : Finset (Fin n)).powersetCard 2) :
    ∃ L : List (EdgePair n), L.Nodup ∧ (∀ e, e ∈ L ↔ e.toFinset ∈ E) ∧
      ofFinset E (fun F hF ↦ by rw [(Finset.mem_powersetCard.mp (hE hF)).2]) =
        ofEdgePairList L := by
  classical
  let E_pair : Finset (EdgePair n) := Finset.univ.filter (fun e : EdgePair n ↦ e.toFinset ∈ E)
  refine ⟨E_pair.toList, E_pair.nodup_toList, fun e ↦ ?_, ?_⟩
  · simp [E_pair]
  · have himg : E_pair.image EdgePair.toFinset = E := by
      ext F
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, E_pair]
      constructor
      · rintro ⟨e, he, rfl⟩; exact he
      · intro hF
        obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp (hE hF)).2
        exact ⟨EdgePair.mk' huv, by simpa using hF, EdgePair.toFinset_mk' huv⟩
    apply HypergraphM.ext
    rw [ofFinset_edges, ofEdgePairList_edges, ← himg,
      Finset.image_val_of_injOn (fun _ _ _ _ h ↦ EdgePair.toFinset_injective h),
      ← Multiset.map_coe, Finset.coe_toList]

private lemma ofEdgePairList_univ_eq_completeUniform_two (n : ℕ) :
    ofEdgePairList (Finset.univ : Finset (EdgePair n)).toList =
      completeUniform n 2 (by norm_num) := by
  classical
  have himg : (Finset.univ : Finset (EdgePair n)).image EdgePair.toFinset =
      (Finset.univ : Finset (Fin n)).powersetCard 2 := by
    ext F
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_powersetCard]
    constructor
    · rintro ⟨e, rfl⟩; exact ⟨Finset.subset_univ _, e.card_toFinset⟩
    · rintro ⟨_, hcard⟩
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
      exact ⟨EdgePair.mk' huv, EdgePair.toFinset_mk' huv⟩
  apply HypergraphM.ext
  rw [ofEdgePairList_edges, completeUniform_def, ofFinset_edges, ← himg,
    Finset.image_val_of_injOn (fun _ _ _ _ h ↦ EdgePair.toFinset_injective h),
    ← Multiset.map_coe, Finset.coe_toList]

private lemma card_edgeFinset_eq_ncard_edgeSet (n : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    G.edgeFinset.card = G.edgeSet.ncard := by
  rw [← Set.ncard_coe_finset G.edgeFinset, SimpleGraph.coe_edgeFinset]

/-- Simple-graph identification: `G(n, p; binom([n], 2))` equals the pushforward of
Mathlib's binomial random graph `G(Fin n, p)` under `Multigraph.ofSimpleGraph`. -/
theorem binomialMultigraph_completeUniform_two_eq_map_ofSimpleGraph (n : ℕ) (p : I) :
    binomialMultigraph p (completeUniform n 2 (by norm_num)) =
      (SimpleGraph.binomialRandom (Fin n) p).map Multigraph.ofSimpleGraph := by
  classical
  apply Measure.ext_of_singleton
  intro G
  rw [← ofEdgePairList_univ_eq_completeUniform_two n,
    binomialMultigraph_ofEdgePairList_nodup_singleton p _ (Finset.nodup_toList _),
    Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton G)]
  by_cases hG : G.IsSimple
  · have hcond : SimpleOnList (Finset.univ : Finset (EdgePair n)).toList G :=
      fun e ↦ ⟨fun _ ↦ hG e, fun hn ↦ (hn (Finset.mem_toList.mpr (Finset.mem_univ e))).elim⟩
    simp only [hcond, ↓reduceIte]
    have hpre : Multigraph.ofSimpleGraph ⁻¹' {G} = {G.toSimpleGraph} := by
      ext H
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun heq ↦ by rw [← heq, Multigraph.toSimpleGraph_ofSimpleGraph],
        fun heq ↦ heq ▸ Multigraph.ofSimpleGraph_toSimpleGraph_of_isSimple hG⟩
    rw [hpre, SimpleGraph.binomialRandom_singleton, Nat.card_fin]
    have htoFinset : (Finset.univ : Finset (EdgePair n)).toList.toFinset = Finset.univ := by
      ext e; simp
    rw [htoFinset]
    let A : Finset (EdgePair n) := Finset.univ.filter (fun e ↦ G e = 1)
    have hAcard : A.card = G.toSimpleGraph.edgeSet.ncard := by
      rw [← card_edgeFinset_eq_ncard_edgeSet n G.toSimpleGraph]
      refine Finset.card_bij (fun e _ ↦ e.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
      · intro ⟨s, hdiag⟩ he
        induction s using Sym2.ind with | _ u v =>
        rw [SimpleGraph.mem_edgeFinset]
        have hs := (Finset.mem_filter.mp he).2
        have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hdiag
        have hmk : (⟨s(u, v), hdiag⟩ : EdgePair n) = EdgePair.mk' huv := rfl
        exact (G.toSimpleGraph_adj_iff huv).mpr (by rw [← hmk, hs])
      · intro s hs
        rw [SimpleGraph.mem_edgeFinset] at hs
        have hnd : ¬ s.IsDiag := G.toSimpleGraph.not_isDiag_of_mem_edgeSet hs
        refine ⟨⟨s, hnd⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        induction s using Sym2.ind with | _ u v =>
        have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hnd
        have hmk : (⟨s(u, v), hnd⟩ : EdgePair n) = EdgePair.mk' huv := rfl
        have h1 : 1 ≤ G (EdgePair.mk' huv) := (G.toSimpleGraph_adj_iff huv).mp (by simpa using hs)
        have hle : G (EdgePair.mk' huv) ≤ 1 := hG _
        rw [hmk]
        omega
    have hcompcard : (Finset.univ \ A).card = n.choose 2 - G.toSimpleGraph.edgeSet.ncard := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ,
        card_edgePair, hAcard]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e : EdgePair n ↦ G e = 1)]
    have hcoe_p : ENNReal.ofReal (p : ℝ) = (unitInterval.toNNReal p : ℝ≥0∞) := by
      rw [← unitInterval.coe_toNNReal p, ENNReal.ofReal_coe_nnreal]
    have hcoe_sp : ENNReal.ofReal (1 - (p : ℝ)) = (unitInterval.toNNReal (σ p) : ℝ≥0∞) := by
      rw [← unitInterval.coe_symm_eq p, ← unitInterval.coe_toNNReal (σ p),
        ENNReal.ofReal_coe_nnreal]
    have hprod1 :
        ∏ e ∈ Finset.univ.filter (fun e ↦ G e = 1),
          (if G e = 1 then ENNReal.ofReal (p : ℝ) else ENNReal.ofReal (1 - (p : ℝ))) =
        (unitInterval.toNNReal p : ℝ≥0∞) ^ G.toSimpleGraph.edgeSet.ncard := by
      have heq : ∏ e ∈ Finset.univ.filter (fun e ↦ G e = 1),
          (if G e = 1 then ENNReal.ofReal (p : ℝ) else ENNReal.ofReal (1 - (p : ℝ))) =
          ∏ _ ∈ A, ENNReal.ofReal (p : ℝ) :=
        Finset.prod_congr rfl fun e he ↦ by simp [(Finset.mem_filter.mp he).2]
      rw [heq, Finset.prod_const, hAcard, hcoe_p]
    have hprod2 :
        ∏ e ∈ Finset.univ.filter (fun e ↦ ¬ G e = 1),
          (if G e = 1 then ENNReal.ofReal (p : ℝ) else ENNReal.ofReal (1 - (p : ℝ))) =
        (unitInterval.toNNReal (σ p) : ℝ≥0∞) ^ (n.choose 2 - G.toSimpleGraph.edgeSet.ncard) := by
      have hfil : Finset.univ.filter (fun e : EdgePair n ↦ ¬ G e = 1) = Finset.univ \ A := by
        ext e; simp [A]
      have heq : ∏ e ∈ Finset.univ.filter (fun e ↦ ¬ G e = 1),
          (if G e = 1 then ENNReal.ofReal (p : ℝ) else ENNReal.ofReal (1 - (p : ℝ))) =
          ∏ _ ∈ Finset.univ.filter (fun e : EdgePair n ↦ ¬ G e = 1),
            ENNReal.ofReal (1 - (p : ℝ)) :=
        Finset.prod_congr rfl fun e he ↦ by simp [(Finset.mem_filter.mp he).2]
      rw [heq, Finset.prod_const, hfil, hcompcard, hcoe_sp]
    rw [hprod1, hprod2]
  · have hnot : ¬ SimpleOnList (Finset.univ : Finset (EdgePair n)).toList G := by
      intro h; apply hG; intro e; exact (h e).1 (Finset.mem_toList.mpr (Finset.mem_univ e))
    simp only [hnot, ↓reduceIte]
    have hempty : Multigraph.ofSimpleGraph ⁻¹' {G} = ∅ := by
      ext H
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro heq
      exact hG (heq ▸ Multigraph.isSimple_ofSimpleGraph H)
    rw [hempty, measure_empty]

/-- Projecting `G(n, p; binom([n], 2))` via `Multigraph.toSimpleGraph` yields
Mathlib's binomial random graph `G(Fin n, p)`. -/
theorem map_toSimpleGraph_binomialMultigraph_completeUniform_two (n : ℕ) (p : I) :
    (binomialMultigraph p (completeUniform n 2 (by norm_num))).map Multigraph.toSimpleGraph =
      SimpleGraph.binomialRandom (Fin n) p := by
  rw [binomialMultigraph_completeUniform_two_eq_map_ofSimpleGraph,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  have hcomp : Multigraph.toSimpleGraph ∘ Multigraph.ofSimpleGraph (n := n) = id :=
    funext Multigraph.toSimpleGraph_ofSimpleGraph
  rw [hcomp, Measure.map_id]

private def simpleGraphOfUniformTwo {n : ℕ} (H : TauCeti.UniformHypergraph 2 (Fin n)) :
    SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet
    {e : Sym2 (Fin n) | ∃ F ∈ H.edges, ∃ h : ¬ e.IsDiag, EdgePair.toFinset ⟨e, h⟩ = F}

private lemma mem_edgeSet_simpleGraphOfUniformTwo {n : ℕ}
    (H : TauCeti.UniformHypergraph 2 (Fin n)) (e : EdgePair n) :
    e.1 ∈ (simpleGraphOfUniformTwo H).edgeSet ↔ e.toFinset ∈ H.edges := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with | _ u v =>
  have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using he
  simp only [simpleGraphOfUniformTwo, SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj,
    Set.mem_ofPred_eq, ne_eq]
  constructor
  · rintro ⟨⟨F, hF, hnd, htoF⟩, _⟩
    have hsub : (⟨s(u, v), hnd⟩ : EdgePair n) = ⟨s(u, v), he⟩ := rfl
    rwa [← hsub, htoF]
  · intro hmem
    exact ⟨⟨_, hmem, he, rfl⟩, huv⟩

private lemma binomialMultigraph_one_uniformTwo (n : ℕ)
    (H : TauCeti.UniformHypergraph 2 (Fin n)) :
    binomialMultigraph 1 (UniformHypergraph.toHypergraphM le_rfl H) =
      Measure.dirac (Multigraph.ofSimpleGraph (simpleGraphOfUniformTwo H)) := by
  classical
  rcases ofFinset_powersetCard_two_eq_ofEdgePairList H.edges H.edges_subset_powersetCard with
    ⟨L, hLnodup, hLmem, hLeq⟩
  have h1 : UniformHypergraph.toHypergraphM le_rfl H = ofEdgePairList L := hLeq
  apply Measure.ext_of_singleton
  intro G
  rw [h1, binomialMultigraph_ofEdgePairList_nodup_singleton 1 L hLnodup G,
    Measure.dirac_apply' _ (MeasurableSet.singleton G), Set.indicator, Pi.one_apply]
  by_cases hG : G = Multigraph.ofSimpleGraph (simpleGraphOfUniformTwo H)
  · subst hG
    have hcond : SimpleOnList L (Multigraph.ofSimpleGraph (simpleGraphOfUniformTwo H)) := by
      intro e
      refine ⟨fun _ ↦ Multigraph.isSimple_ofSimpleGraph _ e, fun hnL ↦ ?_⟩
      have hnotG : e.1 ∉ (simpleGraphOfUniformTwo H).edgeSet :=
        fun hc ↦ hnL ((hLmem e).mpr ((mem_edgeSet_simpleGraphOfUniformTwo H e).mp hc))
      simp [hnotG]
    have hprod : ∏ e ∈ L.toFinset,
        (if Multigraph.ofSimpleGraph (simpleGraphOfUniformTwo H) e = 1
          then ENNReal.ofReal ((1 : I) : ℝ)
          else ENNReal.ofReal (1 - ((1 : I) : ℝ))) = 1 := by
      refine Finset.prod_eq_one fun e he ↦ ?_
      have hin : e.1 ∈ (simpleGraphOfUniformTwo H).edgeSet :=
        (mem_edgeSet_simpleGraphOfUniformTwo H e).mpr ((hLmem e).mp (List.mem_toFinset.mp he))
      simp [hin]
    simp only [hcond, Set.mem_singleton_iff, ↓reduceIte]
    exact hprod
  · have hnot' : ¬ Multigraph.ofSimpleGraph (simpleGraphOfUniformTwo H) = G := fun hc ↦ hG hc.symm
    simp only [Set.mem_singleton_iff, hnot', ↓reduceIte]
    by_cases hcond : SimpleOnList L G
    · simp only [hcond, ↓reduceIte]
      have hex : ∃ e ∈ L.toFinset, G e = 0 := by
        by_contra hall
        push Not at hall
        apply hG
        ext e
        by_cases heL : e ∈ L
        · have hne0 : G e ≠ 0 := hall e (List.mem_toFinset.mpr heL)
          have hle1 : G e ≤ 1 := (hcond e).1 heL
          have hin : e.1 ∈ (simpleGraphOfUniformTwo H).edgeSet :=
            (mem_edgeSet_simpleGraphOfUniformTwo H e).mpr ((hLmem e).mp heL)
          simp only [Multigraph.ofSimpleGraph_apply, hin, ↓reduceIte]; omega
        · have h0 : G e = 0 := (hcond e).2 heL
          have hnotin : e.1 ∉ (simpleGraphOfUniformTwo H).edgeSet :=
            fun hc ↦ heL ((hLmem e).mpr ((mem_edgeSet_simpleGraphOfUniformTwo H e).mp hc))
          simp [hnotin, h0]
      obtain ⟨e₀, he₀, hG0⟩ := hex
      exact Finset.prod_eq_zero he₀ (by simp [hG0])
    · simp only [hcond, ↓reduceIte]

/-- Projecting `G(n, 1; ℍ_{n,m;2})` via `Multigraph.toSimpleGraph` yields
`SimpleGraph.uniformRandom (Fin n) m`. -/
theorem map_toSimpleGraph_uniformRandomHypergraphMultigraph_one_two (n m : ℕ) :
    (uniformRandomHypergraphMultigraph n 2 le_rfl 1 m).map Multigraph.toSimpleGraph =
      SimpleGraph.uniformRandom (Fin n) m := by
  classical
  rw [uniformRandomHypergraphMultigraph_def, Measure.map_bind Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable]
  have hbind :
      (UniformHypergraph.uniformLaw n 2 m).bind
          (fun H ↦ (binomialMultigraph 1 (UniformHypergraph.toHypergraphM le_rfl H)).map
            Multigraph.toSimpleGraph) =
        (UniformHypergraph.uniformLaw n 2 m).map simpleGraphOfUniformTwo := by
    have hcongr :
        (fun H : TauCeti.UniformHypergraph 2 (Fin n) ↦
            (binomialMultigraph 1 (UniformHypergraph.toHypergraphM le_rfl H)).map
              Multigraph.toSimpleGraph) =
          (fun H ↦ Measure.dirac (simpleGraphOfUniformTwo H)) := by
      funext H
      rw [binomialMultigraph_one_uniformTwo n H, Measure.map_dirac' Measurable.of_discrete,
        Multigraph.toSimpleGraph_ofSimpleGraph]
    rw [hcongr]
    ext S _
    rw [Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
      Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    have hfn : (fun a ↦ Measure.dirac (simpleGraphOfUniformTwo a) S) =
        (simpleGraphOfUniformTwo ⁻¹' S).indicator 1 := by
      funext a
      exact Measure.dirac_apply' (simpleGraphOfUniformTwo a) MeasurableSet.of_discrete
    rw [hfn, lintegral_indicator_one MeasurableSet.of_discrete]
  rw [hbind]
  have hbij : Set.BijOn simpleGraphOfUniformTwo
      {H : TauCeti.UniformHypergraph 2 (Fin n) | H.edges.card = m}
      {G : SimpleGraph (Fin n) | G.edgeSet.ncard = m} := by
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      simp only [Set.mem_ofPred_eq] at hH ⊢
      rw [← card_edgeFinset_eq_ncard_edgeSet n (simpleGraphOfUniformTwo H), ← hH]
      refine Finset.card_bij (fun s _ ↦ Finset.univ.filter (fun v ↦ v ∈ s)) ?_ ?_ ?_
      · intro s hs
        rw [SimpleGraph.mem_edgeFinset] at hs
        exact (mem_edgeSet_simpleGraphOfUniformTwo H
          ⟨s, (simpleGraphOfUniformTwo H).not_isDiag_of_mem_edgeSet hs⟩).mp hs
      · intro s₁ hs₁ s₂ hs₂ heq
        rw [SimpleGraph.mem_edgeFinset] at hs₁ hs₂
        let e₁ : EdgePair n := ⟨s₁, (simpleGraphOfUniformTwo H).not_isDiag_of_mem_edgeSet hs₁⟩
        let e₂ : EdgePair n := ⟨s₂, (simpleGraphOfUniformTwo H).not_isDiag_of_mem_edgeSet hs₂⟩
        have heq' : e₁.toFinset = e₂.toFinset := heq
        exact congrArg Subtype.val (EdgePair.toFinset_injective heq')
      · intro F hF
        obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (H.edge_card F hF)
        have hin : (EdgePair.mk' huv).1 ∈ (simpleGraphOfUniformTwo H).edgeSet :=
          (mem_edgeSet_simpleGraphOfUniformTwo H (EdgePair.mk' huv)).mpr (by simpa using hF)
        refine ⟨(EdgePair.mk' huv).1, SimpleGraph.mem_edgeFinset.mpr hin, ?_⟩
        ext w; simp [Sym2.mem_iff]
    · intro H₁ _ H₂ _ heq
      apply TauCeti.UniformHypergraph.ext
      ext F
      constructor
      · intro hF
        obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (H₁.edge_card F hF)
        have h1 : (EdgePair.mk' huv).1 ∈ (simpleGraphOfUniformTwo H₁).edgeSet :=
          (mem_edgeSet_simpleGraphOfUniformTwo H₁ (EdgePair.mk' huv)).mpr (by simpa using hF)
        rw [heq] at h1
        simpa using (mem_edgeSet_simpleGraphOfUniformTwo H₂ (EdgePair.mk' huv)).mp h1
      · intro hF
        obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (H₂.edge_card F hF)
        have h2 : (EdgePair.mk' huv).1 ∈ (simpleGraphOfUniformTwo H₂).edgeSet :=
          (mem_edgeSet_simpleGraphOfUniformTwo H₂ (EdgePair.mk' huv)).mpr (by simpa using hF)
        rw [← heq] at h2
        simpa using (mem_edgeSet_simpleGraphOfUniformTwo H₁ (EdgePair.mk' huv)).mp h2
    · intro G hG
      simp only [Set.mem_ofPred_eq] at hG
      let E : Finset (Finset (Fin n)) :=
        (Finset.univ.filter (fun e : EdgePair n ↦ e.1 ∈ G.edgeSet)).image EdgePair.toFinset
      have hEsub : E ⊆ (Finset.univ : Finset (Fin n)).powersetCard 2 := by
        intro F hF
        rcases Finset.mem_image.mp hF with ⟨e, _, rfl⟩
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, e.card_toFinset⟩
      let H := uniformHypergraphOfSubset E hEsub
      have hHcard : H.edges.card = m := by
        dsimp only [H, uniformHypergraphOfSubset_edges, E]
        rw [Finset.card_image_of_injective _ EdgePair.toFinset_injective, ← hG,
          ← card_edgeFinset_eq_ncard_edgeSet n G]
        refine Finset.card_bij (fun e _ ↦ e.1)
          (fun _ he ↦ SimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp he).2)
          (fun _ _ _ _ h ↦ Subtype.ext h) fun s hs ↦ ?_
        rw [SimpleGraph.mem_edgeFinset] at hs
        exact ⟨⟨s, G.not_isDiag_of_mem_edgeSet hs⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hs⟩, rfl⟩
      refine ⟨H, hHcard, ?_⟩
      ext u v
      by_cases huv : u = v
      · subst huv; simp
      · have he_edge :
            (EdgePair.mk' huv).1 ∈ (simpleGraphOfUniformTwo H).edgeSet ↔
              (EdgePair.mk' huv).1 ∈ G.edgeSet := by
          rw [mem_edgeSet_simpleGraphOfUniformTwo H (EdgePair.mk' huv)]
          simp only [H, uniformHypergraphOfSubset_edges, E, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and, EdgePair.toFinset_injective.eq_iff]
          exact ⟨fun ⟨e, he, h⟩ ↦ h ▸ he, fun h ↦ ⟨_, h, rfl⟩⟩
        simpa [SimpleGraph.mem_edgeSet] using he_edge
  exact hbij.map_uniformOn

end RandomGraphBridges

/-! ### 4. Threshold functions (Definitions 1 & 2) and Conjecture 1 -/

section ThresholdDefinitions

/-- Threshold function for a multigraph property in `G(n, p; ℋ n)`: for every sequence
`p : ℕ → I` with `0 < (p n : ℝ)` eventually, `Pr(G(n, p n; ℋ n) ∈ P n) → 0` when `p ≪ c` and
`→ 1` when `p ≫ c`. -/
def HasThreshold (ℋ : (n : ℕ) → HypergraphM n)
    (P : (n : ℕ) → Set (Multigraph n)) (c : ℕ → ℝ) : Prop :=
  ∀ p : ℕ → I, (∀ᶠ n in atTop, 0 < (p n : ℝ)) →
    (AsymptoticallyMuchSmaller (fun n ↦ (p n : ℝ)) c →
      Tendsto (fun n ↦ (HypergraphM.binomialMultigraph (p n) (ℋ n)).real (P n)) atTop (𝓝 0)) ∧
    (AsymptoticallyMuchLarger (fun n ↦ (p n : ℝ)) c →
      Tendsto (fun n ↦ (HypergraphM.binomialMultigraph (p n) (ℋ n)).real (P n)) atTop (𝓝 1))

/-- Definitional unfolding of `HasThreshold`. -/
lemma hasThreshold_def (ℋ : (n : ℕ) → HypergraphM n)
    (P : (n : ℕ) → Set (Multigraph n)) (c : ℕ → ℝ) :
    HasThreshold ℋ P c =
      (∀ p : ℕ → I, (∀ᶠ n in atTop, 0 < (p n : ℝ)) →
        (AsymptoticallyMuchSmaller (fun n ↦ (p n : ℝ)) c →
          Tendsto (fun n ↦ (HypergraphM.binomialMultigraph (p n) (ℋ n)).real (P n))
            atTop (𝓝 0)) ∧
        (AsymptoticallyMuchLarger (fun n ↦ (p n : ℝ)) c →
          Tendsto (fun n ↦ (HypergraphM.binomialMultigraph (p n) (ℋ n)).real (P n))
            atTop (𝓝 1))) := rfl

@[simp, grind =] lemma hasThreshold_iff (ℋ : (n : ℕ) → HypergraphM n)
    (P : (n : ℕ) → Set (Multigraph n)) (c : ℕ → ℝ) :
    HasThreshold ℋ P c ↔
      ∀ p : ℕ → I, (∀ᶠ n in atTop, 0 < (p n : ℝ)) →
        (AsymptoticallyMuchSmaller (fun n ↦ (p n : ℝ)) c →
          Tendsto (fun n ↦ (HypergraphM.binomialMultigraph (p n) (ℋ n)).real (P n))
            atTop (𝓝 0)) ∧
        (AsymptoticallyMuchLarger (fun n ↦ (p n : ℝ)) c →
          Tendsto (fun n ↦ (HypergraphM.binomialMultigraph (p n) (ℋ n)).real (P n))
            atTop (𝓝 1)) := Iff.rfl

/-- Threshold function for a multigraph property in `G(n, p; ℍ_{n,q;k})` (`k ≥ 3`): for all
sequences `p q : ℕ → I` with `0 < (p n : ℝ) * (q n : ℝ)` eventually,
`Pr(G(n, p n; ℍ_{n,q n;k}) ∈ P n) → 0` when `p n * q n ≪ c n` and `→ 1` when
`p n * q n ≫ c n`. -/
def HasRandomHypergraphThreshold (k : ℕ) (hk : 3 ≤ k)
    (P : (n : ℕ) → Set (Multigraph n)) (c : ℕ → ℝ) : Prop :=
  ∀ p q : ℕ → I, (∀ᶠ n in atTop, 0 < (p n : ℝ) * (q n : ℝ)) →
    (AsymptoticallyMuchSmaller (fun n ↦ (p n : ℝ) * (q n : ℝ)) c →
      Tendsto (fun n ↦ (HypergraphM.binomialRandomHypergraphMultigraph n k (by omega)
        (p n) (q n)).real (P n)) atTop (𝓝 0)) ∧
    (AsymptoticallyMuchLarger (fun n ↦ (p n : ℝ) * (q n : ℝ)) c →
      Tendsto (fun n ↦ (HypergraphM.binomialRandomHypergraphMultigraph n k (by omega)
        (p n) (q n)).real (P n)) atTop (𝓝 1))

/-- Definitional unfolding of `HasRandomHypergraphThreshold`. -/
lemma hasRandomHypergraphThreshold_def (k : ℕ) (hk : 3 ≤ k)
    (P : (n : ℕ) → Set (Multigraph n)) (c : ℕ → ℝ) :
    HasRandomHypergraphThreshold k hk P c =
      (∀ p q : ℕ → I, (∀ᶠ n in atTop, 0 < (p n : ℝ) * (q n : ℝ)) →
        (AsymptoticallyMuchSmaller (fun n ↦ (p n : ℝ) * (q n : ℝ)) c →
          Tendsto (fun n ↦ (HypergraphM.binomialRandomHypergraphMultigraph n k (by omega)
            (p n) (q n)).real (P n)) atTop (𝓝 0)) ∧
        (AsymptoticallyMuchLarger (fun n ↦ (p n : ℝ) * (q n : ℝ)) c →
          Tendsto (fun n ↦ (HypergraphM.binomialRandomHypergraphMultigraph n k (by omega)
            (p n) (q n)).real (P n)) atTop (𝓝 1))) := rfl

@[simp, grind =] lemma hasRandomHypergraphThreshold_iff (k : ℕ) (hk : 3 ≤ k)
    (P : (n : ℕ) → Set (Multigraph n)) (c : ℕ → ℝ) :
    HasRandomHypergraphThreshold k hk P c ↔
      ∀ p q : ℕ → I, (∀ᶠ n in atTop, 0 < (p n : ℝ) * (q n : ℝ)) →
        (AsymptoticallyMuchSmaller (fun n ↦ (p n : ℝ) * (q n : ℝ)) c →
          Tendsto (fun n ↦ (HypergraphM.binomialRandomHypergraphMultigraph n k (by omega)
            (p n) (q n)).real (P n)) atTop (𝓝 0)) ∧
        (AsymptoticallyMuchLarger (fun n ↦ (p n : ℝ) * (q n : ℝ)) c →
          Tendsto (fun n ↦ (HypergraphM.binomialRandomHypergraphMultigraph n k (by omega)
            (p n) (q n)).real (P n)) atTop (𝓝 1)) := Iff.rfl

/-- Bollobás–Thomason conjecture for binomial random multigraphs: for every fixed `k ≥ 3` and
every sequence of non-trivial monotone increasing multigraph properties `P`, `P` admits a
threshold function in `G(n, p; binom([n], k))`. -/
def BollobasThomasonMultigraphConjecture : Prop :=
  ∀ k : ℕ, (hk : 3 ≤ k) →
    ∀ P : (n : ℕ) → Set (Multigraph n),
      (∀ n, 2 ≤ n → Multigraph.IsNonTrivial (P n)) →
      (∀ n, Multigraph.IsMonotoneIncreasing (P n)) →
      ∃ c : ℕ → ℝ, HasThreshold (fun n ↦ HypergraphM.completeUniform n k (by omega)) P c

/-- Definitional unfolding of `BollobasThomasonMultigraphConjecture`. -/
lemma bollobasThomasonMultigraphConjecture_def :
    BollobasThomasonMultigraphConjecture =
      (∀ k : ℕ, (hk : 3 ≤ k) →
        ∀ P : (n : ℕ) → Set (Multigraph n),
          (∀ n, 2 ≤ n → Multigraph.IsNonTrivial (P n)) →
          (∀ n, Multigraph.IsMonotoneIncreasing (P n)) →
          ∃ c : ℕ → ℝ, HasThreshold (fun n ↦ HypergraphM.completeUniform n k (by omega)) P c) := rfl

end ThresholdDefinitions

end Papers.arxiv_2401_00543
