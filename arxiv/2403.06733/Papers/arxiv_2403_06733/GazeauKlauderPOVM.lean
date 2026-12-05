module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. G. Amosov, A. S. Mokeev, A. N. Pechen,
   "On the construction of a quantum channel corresponding to non-commutative graph for a qubit
   interacting with quantum oscillator", arXiv:2403.06733 (v1),
   https://arxiv.org/abs/2403.06733v1, DOI: https://doi.org/10.1134/S1995080221100036. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Papers.arxiv_2403_06733.GazeauKlauderStates
public import Papers.arxiv_2403_06733.GeneralizedChannel
public import TauCeti.MeasureTheory.MeasurableSpace.Embedding

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gazeau–Klauder Dynamical POVM, Generalized Quantum Channel, and Quantum Anticlique

This module completes the formalization of Section 3 of G. G. Amosov, A. S. Mokeev, and
A. N. Pechen, *"On the construction of a quantum channel corresponding to non-commutative graph
for a qubit interacting with quantum oscillator"* (`arXiv:2403.06733v1`).

Over the outcome space `Ω = ℝ² ⊕ ℝ² ⊕ {pt}`, we assemble the `σ`-finite measure
`ν = (dτ₁ × dμ) ⊕ (dτ₂ × dμ) ⊕ δ_{pt}` and the operator-valued POVM density
`M = M₁ ⊕ M₂ ⊕ M₃` (`jcPOVM : OperatorDensityPOVM JCHilbertSpace p.jcOutcomeMeasure`), prove
exact Gazeau–Klauder resolutions of the orthogonal projections `P₁`, `P₂`, and `P₃`, establish
unitary orbit covariance under `U_t = exp(-i t H)`, instantiate the generalized quantum channel
and graph channel of Theorems 1 and 2, and prove that `P₃` (`dim H₃ = K₀ ≥ 3`) is an explicit
Knill–Laflamme quantum anticlique for the resulting non-commutative operator graph (while the
full space `⊤` is not an anticlique).

## Main declarations

- `Papers.arxiv_2403_06733.JCOutcomeSpace`,
  `Papers.arxiv_2403_06733.JCParams.jcMeasure1`,
  `Papers.arxiv_2403_06733.JCParams.jcMeasure2`,
  `Papers.arxiv_2403_06733.JCParams.jcOutcomeMeasure`: outcome space `ℝ² ⊕ ℝ² ⊕ Unit` and its
  `σ`-finite direct-sum reference measure (`instSigmaFiniteJcOutcomeMeasure`).
- `Papers.arxiv_2403_06733.JCParams.jcPOVMDensity`,
  `Papers.arxiv_2403_06733.JCParams.jcPOVM`: operator-valued POVM density
  `|J, x, y⟩⟨J, x, y| ⊕ |S, x, y⟩⟨S, x, y| ⊕ P₃` satisfying the full `OperatorDensityPOVM`
  contract (`∫ P(ω) dν(ω) = I`).
- `Papers.arxiv_2403_06733.JCParams.jcPOVM_measure_branch1_univ`,
  `Papers.arxiv_2403_06733.JCParams.jcPOVM_measure_branch2_univ`,
  `Papers.arxiv_2403_06733.JCParams.jcPOVM_measure_branch3_singleton`,
  `Papers.arxiv_2403_06733.JCParams.jcPOVM_measure_decomp`: component decompositions
  `M = M₁ ⊕ M₂ ⊕ M₃` with `M₁(ℝ²) = P₁`, `M₂(ℝ²) = P₂`, `M₃({pt}) = P₃`, `M₃(∅) = 0`.
- `Papers.arxiv_2403_06733.jcTimeShift`,
  `Papers.arxiv_2403_06733.JCParams.unitaryEvolution_conj_jcPOVMDensity`: dynamical orbit
  covariance `U_t P(ω) U_{-t} = P(jcTimeShift t ω)`.
- `Papers.arxiv_2403_06733.JCParams.jcGeneralizedDualChannel`,
  `Papers.arxiv_2403_06733.JCParams.jcGraphChannelDual`,
  `Papers.arxiv_2403_06733.JCParams.jcGeneralizedDualChannel_properties`,
  `Papers.arxiv_2403_06733.JCParams.jcComplementaryChannel_determines_operatorGraph`:
  Section 3 instantiation of Theorems 1 and 2.
- `Papers.arxiv_2403_06733.JCParams.isQuantumAnticlique_jcPOVM_ultraweakOperatorGraph`,
  `Papers.arxiv_2403_06733.JCParams.isQuantumAnticlique_jcPOVM_normOperatorGraph`,
  `Papers.arxiv_2403_06733.JCParams.isQuantumAnticlique_jcGraphChannelDual`,
  `Papers.arxiv_2403_06733.JCParams.not_isQuantumAnticlique_jcPOVM_top`: explicit
  `K₀`-dimensional (`K₀ ≥ 3`) Knill–Laflamme quantum anticlique `H₃` and non-triviality of the
  generated non-commutative operator graph (`¬ IsQuantumAnticlique ... ⊤`).

## Source correspondence

Corresponds to Section 3 (`main.tex` lines 201–216) of `main.tex`
(`arXiv:2403.06733v1`).

## Formalization Notes

None in this module.
-/

@[expose] public section

noncomputable section

open ComplexConjugate Filter InnerProductSpace MeasureTheory ProbabilityTheory QuantumInfo Real
open Set Submodule TauCeti Topology
open scoped ComplexOrder ENNReal InnerProductSpace NNReal QuantumInfo

namespace Papers.arxiv_2403_06733

/-- Direct-sum outcome space `Ω = ℝ² ⊕ ℝ² ⊕ Unit` for the Gazeau–Klauder dynamical POVM. -/
abbrev JCOutcomeSpace : Type := (ℝ × ℝ) ⊕ (ℝ × ℝ) ⊕ Unit

/-- Phase-space time translation `(x, y) ↦ (x, y + t)` on the two Gazeau–Klauder `ℝ²` branches and
identity on the isolated atom `{pt}`. -/
def jcTimeShift (t : ℝ) : JCOutcomeSpace → JCOutcomeSpace
  | .inl (x, y) => .inl (x, y + t)
  | .inr (.inl (x, y)) => .inr (.inl (x, y + t))
  | .inr (.inr ()) => .inr (.inr ())

@[simp]
theorem jcTimeShift_inl (t x y : ℝ) :
    jcTimeShift t (.inl (x, y)) = .inl (x, y + t) := rfl

@[simp]
theorem jcTimeShift_inr_inl (t x y : ℝ) :
    jcTimeShift t (.inr (.inl (x, y))) = .inr (.inl (x, y + t)) := rfl

@[simp]
theorem jcTimeShift_inr_inr (t : ℝ) :
    jcTimeShift t (.inr (.inr ())) = .inr (.inr ()) := rfl

private lemma continuous_sum_finset {ι α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integrable_sum_finset {ι α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact integrable_zero α E μ
  | insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_sum_finset {ι α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    have hi_int := hf i (Finset.mem_insert_self i t)
    have ht_int : ∀ j ∈ t, Integrable (f j) μ :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [integral_add hi_int (integrable_sum_finset t ht_int), ih ht_int]

private lemma ext_inner_self_of_isSymmetric {S T : JCHilbertSpace →L[ℂ] JCHilbertSpace}
    (hS : (S : JCHilbertSpace →ₗ[ℂ] JCHilbertSpace).IsSymmetric)
    (hT : (T : JCHilbertSpace →ₗ[ℂ] JCHilbertSpace).IsSymmetric)
    (hdiag : ∀ ξ : JCHilbertSpace, ⟪ξ, S ξ⟫_ℂ = ⟪ξ, T ξ⟫_ℂ) : S = T := by
  ext η
  refine ext_inner_left ℂ fun ξ ↦ ?_
  have hpol : ∀ L : JCHilbertSpace →L[ℂ] JCHilbertSpace,
      (4 : ℂ) * ⟪ξ, L η⟫_ℂ =
        ⟪ξ + η, L (ξ + η)⟫_ℂ - ⟪ξ - η, L (ξ - η)⟫_ℂ -
          Complex.I * ⟪ξ + Complex.I • η, L (ξ + Complex.I • η)⟫_ℂ +
          Complex.I * ⟪ξ - Complex.I • η, L (ξ - Complex.I • η)⟫_ℂ := fun L ↦ by
    simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I]
    ring_nf; rw [Complex.I_sq]; ring
  have _ := hS; have _ := hT
  have h4 : (4 : ℂ) * ⟪ξ, S η⟫_ℂ = (4 : ℂ) * ⟪ξ, T η⟫_ℂ := by
    rw [hpol S, hpol T, hdiag, hdiag, hdiag, hdiag]
  exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h4

private lemma continuous_rankOne_self :
    Continuous (fun ψ : JCHilbertSpace ↦ InnerProductSpace.rankOne ℂ ψ ψ) := by
  refine Metric.continuous_iff.mpr fun ψ₀ ε hε ↦ ?_
  let M : ℝ := 2 * ‖ψ₀‖ + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM_pos), fun ψ hdist ↦ ?_⟩
  have hd1 : dist ψ ψ₀ < 1 := lt_of_lt_of_le hdist (min_le_left _ _)
  have hdε : dist ψ ψ₀ < ε / M := lt_of_lt_of_le hdist (min_le_right _ _)
  rw [dist_eq_norm] at hd1 hdε ⊢
  have hnorm_ψ : ‖ψ‖ ≤ ‖ψ₀‖ + 1 := by
    have htri := norm_le_norm_add_norm_sub' ψ ψ₀
    linarith
  have hsplit :
      InnerProductSpace.rankOne ℂ ψ ψ - InnerProductSpace.rankOne ℂ ψ₀ ψ₀ =
        InnerProductSpace.rankOne ℂ (ψ - ψ₀) ψ +
          InnerProductSpace.rankOne ℂ ψ₀ (ψ - ψ₀) := by
    ext ξ
    simp only [sub_apply, add_apply,
      InnerProductSpace.rankOne_apply, inner_sub_left, sub_smul, smul_sub]
    abel
  rw [hsplit]
  calc
    ‖InnerProductSpace.rankOne ℂ (ψ - ψ₀) ψ + InnerProductSpace.rankOne ℂ ψ₀ (ψ - ψ₀)‖
      ≤ ‖InnerProductSpace.rankOne ℂ (ψ - ψ₀) ψ‖ +
          ‖InnerProductSpace.rankOne ℂ ψ₀ (ψ - ψ₀)‖ := norm_add_le _ _
    _ = ‖ψ - ψ₀‖ * ‖ψ‖ + ‖ψ₀‖ * ‖ψ - ψ₀‖ := by
          rw [InnerProductSpace.norm_rankOne, InnerProductSpace.norm_rankOne]
    _ = (‖ψ‖ + ‖ψ₀‖) * ‖ψ - ψ₀‖ := by ring
    _ ≤ M * ‖ψ - ψ₀‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          dsimp [M]; linarith
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hdε hM_pos
    _ = ε := mul_div_cancel₀ ε hM_pos.ne'

namespace JCParams

section OutcomeMeasures

/-- Upper-branch phase-space measure `τ₁(x) dx dμ(y)` on `ℝ × ℝ`. -/
def jcMeasure1 (p : JCParams) : Measure (ℝ × ℝ) :=
  p.gkRadialMeasure1.prod p.jcPhaseMeasure

/-- Definitional unfolding of `JCParams.jcMeasure1`. -/
theorem jcMeasure1_def (p : JCParams) :
    p.jcMeasure1 = p.gkRadialMeasure1.prod p.jcPhaseMeasure := rfl

/-- Lower-branch phase-space measure `τ₂(x) dx dμ(y)` on `ℝ × ℝ`. -/
def jcMeasure2 (p : JCParams) : Measure (ℝ × ℝ) :=
  p.gkRadialMeasure2.prod p.jcPhaseMeasure

/-- Definitional unfolding of `JCParams.jcMeasure2`. -/
theorem jcMeasure2_def (p : JCParams) :
    p.jcMeasure2 = p.gkRadialMeasure2.prod p.jcPhaseMeasure := rfl

/-- `jcMeasure1` is `σ`-finite on `ℝ × ℝ`. -/
instance instSigmaFiniteJcMeasure1 (p : JCParams) : SigmaFinite p.jcMeasure1 := by
  rw [jcMeasure1_def]; infer_instance

/-- `jcMeasure2` is `σ`-finite on `ℝ × ℝ`. -/
instance instSigmaFiniteJcMeasure2 (p : JCParams) : SigmaFinite p.jcMeasure2 := by
  rw [jcMeasure2_def]; infer_instance

/-- Direct-sum reference measure `ν = (dτ₁ × dμ) ⊕ (dτ₂ × dμ) ⊕ δ_{pt}` on
`JCOutcomeSpace = ℝ² ⊕ ℝ² ⊕ Unit`. -/
def jcOutcomeMeasure (p : JCParams) : Measure JCOutcomeSpace :=
  p.jcMeasure1.map Sum.inl +
    (p.jcMeasure2.map Sum.inl).map Sum.inr +
    ((Measure.dirac () : Measure Unit).map Sum.inr).map Sum.inr

/-- Definitional unfolding of `JCParams.jcOutcomeMeasure`. -/
theorem jcOutcomeMeasure_def (p : JCParams) :
    p.jcOutcomeMeasure =
      p.jcMeasure1.map Sum.inl +
        (p.jcMeasure2.map Sum.inl).map Sum.inr +
        ((Measure.dirac () : Measure Unit).map Sum.inr).map Sum.inr := rfl

private lemma sigmaFinite_sum_three {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ₁ : Measure α) [SigmaFinite μ₁] (μ₂ : Measure β) [SigmaFinite μ₂]
    (μ₃ : Measure γ) [IsFiniteMeasure μ₃] :
    SigmaFinite (μ₁.map Sum.inl + (μ₂.map Sum.inl).map Sum.inr +
      (μ₃.map Sum.inr).map Sum.inr : Measure (α ⊕ β ⊕ γ)) := by
  let S₁ := spanningSets μ₁
  let S₂ := spanningSets μ₂
  let S : ℕ → Set (α ⊕ β ⊕ γ) := fun n ↦
    (Sum.inl '' S₁ n) ∪ (Sum.inr '' ((Sum.inl '' S₂ n) ∪ Set.range Sum.inr))
  have hSm : ∀ n, MeasurableSet (S n) := fun n ↦ by
    refine (MeasurableEmbedding.inl.measurableSet_image.mpr (measurableSet_spanningSets μ₁ n)).union
      (MeasurableEmbedding.inr.measurableSet_image.mpr ?_)
    exact (MeasurableEmbedding.inl.measurableSet_image.mpr (measurableSet_spanningSets μ₂ n)).union
      MeasurableEmbedding.inr.measurableSet_range
  refine ⟨⟨{
    set := S
    set_mem := fun _ ↦ trivial
    finite := fun n ↦ by
      simp only [add_apply, Measure.map_apply measurable_inl (hSm n),
        Measure.map_apply measurable_inr (hSm n),
        Measure.map_apply measurable_inl (measurable_inr (hSm n)),
        Measure.map_apply measurable_inr (measurable_inr (hSm n))]
      have hpre1 : Sum.inl ⁻¹' S n = S₁ n := by
        ext x; simp [S]
      have hpre2 : Sum.inl ⁻¹' (Sum.inr ⁻¹' S n) = S₂ n := by
        ext x; simp [S]
      have hpre3 : Sum.inr ⁻¹' (Sum.inr ⁻¹' S n) = Set.univ := by
        ext x; simp [S]
      rw [hpre1, hpre2, hpre3]
      exact ENNReal.add_lt_top.mpr
        ⟨ENNReal.add_lt_top.mpr ⟨measure_spanningSets_lt_top μ₁ n,
          measure_spanningSets_lt_top μ₂ n⟩, measure_lt_top μ₃ Set.univ⟩
    spanning := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      rcases ω with x | (y | z)
      · have hx : x ∈ ⋃ n, S₁ n := by rw [iUnion_spanningSets]; trivial
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
        exact ⟨n, Or.inl ⟨x, hn, rfl⟩⟩
      · have hy : y ∈ ⋃ n, S₂ n := by rw [iUnion_spanningSets]; trivial
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
        exact ⟨n, Or.inr ⟨.inl y, Or.inl ⟨y, hn, rfl⟩, rfl⟩⟩
      · exact ⟨0, Or.inr ⟨.inr z, Or.inr ⟨z, rfl⟩, rfl⟩⟩ }⟩⟩

/-- `jcOutcomeMeasure` is `σ`-finite on `JCOutcomeSpace`. -/
instance instSigmaFiniteJcOutcomeMeasure (p : JCParams) : SigmaFinite p.jcOutcomeMeasure := by
  rw [jcOutcomeMeasure_def]
  exact sigmaFinite_sum_three p.jcMeasure1 p.jcMeasure2 (Measure.dirac ())

end OutcomeMeasures

section BranchResolutions

private lemma hasSum_norm_sq_dressedPlus_eq_norm_sq_starProjection (p : JCParams)
    (ξ : JCHilbertSpace) :
    HasSum (fun k : ℕ ↦ ‖⟪p.dressedPlus (k + 1), ξ⟫_ℂ‖ ^ 2)
      (‖p.subspace1.starProjection ξ‖ ^ 2) := by
  let P₁ := p.subspace1.starProjection
  have hparseval := p.dressedBasis.hasSum_inner_mul_inner (P₁ ξ) (P₁ ξ)
  have hterm : (fun idx : DressedIndex ↦
        ⟪P₁ ξ, p.dressedBasis idx⟫_ℂ * ⟪p.dressedBasis idx, P₁ ξ⟫_ℂ) =
      fun idx : DressedIndex ↦
        match idx with
        | .inl () => 0
        | .inr (.inl k) => ((‖⟪p.dressedPlus (k + 1), ξ⟫_ℂ‖ ^ 2 : ℝ) : ℂ)
        | .inr (.inr _) => 0 := by
    ext idx
    rw [p.dressedBasis_apply idx]
    rcases idx with ⟨⟩ | k | k
    · have hmem : p.dressedVec (.inl ()) ∈ p.subspace3 := p.stateGround_zero_mem_subspace3
      have ho : ⟪p.dressedVec (.inl ()), P₁ ξ⟫_ℂ = 0 := by
        rw [inner_eq_zero_symm]
        exact p.subspace1_orthogonal_subspace3 _ (Submodule.starProjection_apply_mem _ ξ) _ hmem
      simp [ho]
    · have hmem : p.dressedVec (.inr (.inl k)) ∈ p.subspace1 := p.dressedPlus_mem_subspace1 k
      have hsym : ⟪p.dressedVec (.inr (.inl k)), P₁ ξ⟫_ℂ = ⟪p.dressedPlus (k + 1), ξ⟫_ℂ := by
        have hs := Submodule.starProjection_isSymmetric p.subspace1
          (p.dressedVec (.inr (.inl k))) ξ
        have hidem := Submodule.starProjection_eq_self_iff.mpr hmem
        have h1 : ⟪p.dressedVec (.inr (.inl k)), P₁ ξ⟫_ℂ =
            ⟪p.dressedVec (.inr (.inl k)), ξ⟫_ℂ := by
          simpa [P₁, hidem] using hs.symm
        exact h1
      have hsym_l : ⟪P₁ ξ, p.dressedVec (.inr (.inl k))⟫_ℂ =
          starRingEnd ℂ ⟪p.dressedPlus (k + 1), ξ⟫_ℂ := by
        rw [← inner_conj_symm, hsym]
      rw [hsym_l, hsym, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · by_cases hk : k + 1 < p.thresholdK0
      · have hmem : p.dressedVec (.inr (.inr k)) ∈ p.subspace3 :=
          p.dressedMinus_mem_subspace3 (Nat.succ_pos k) hk
        have ho : ⟪p.dressedVec (.inr (.inr k)), P₁ ξ⟫_ℂ = 0 := by
          rw [inner_eq_zero_symm]
          exact p.subspace1_orthogonal_subspace3 _ (Submodule.starProjection_apply_mem _ ξ) _ hmem
        simp [ho]
      · have hk_ge : p.thresholdK0 ≤ k + 1 := Nat.le_of_not_lt hk
        have hmem : p.dressedVec (.inr (.inr k)) ∈ p.subspace2 := by
          have heq : p.dressedVec (.inr (.inr k)) =
              p.dressedMinus ((k + 1 - p.thresholdK0) + p.thresholdK0) := by
            change p.dressedMinus (k + 1) = _
            rw [Nat.sub_add_cancel hk_ge]
          rw [heq]
          exact p.dressedMinus_mem_subspace2 _
        have ho : ⟪p.dressedVec (.inr (.inr k)), P₁ ξ⟫_ℂ = 0 := by
          rw [inner_eq_zero_symm]
          exact p.subspace1_orthogonal_subspace2 _ (Submodule.starProjection_apply_mem _ ξ) _ hmem
        simp [ho]
  have hnorm_cast : ⟪P₁ ξ, P₁ ξ⟫_ℂ = (((‖P₁ ξ‖ ^ 2 : ℝ) : ℂ)) := by
    rw [inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  rw [hterm, hnorm_cast] at hparseval
  have hinj : Function.Injective (fun k : ℕ ↦ (Sum.inr (Sum.inl k) : DressedIndex)) :=
    fun _ _ h ↦ by simpa using h
  have hpull : HasSum (fun k : ℕ ↦ ((‖⟪p.dressedPlus (k + 1), ξ⟫_ℂ‖ ^ 2 : ℝ) : ℂ))
      (((‖P₁ ξ‖ ^ 2 : ℝ) : ℂ)) := by
    refine (Function.Injective.hasSum_iff hinj ?_).mpr hparseval
    rintro (⟨⟩ | k | k) hk
    · simp
    · exact False.elim (hk ⟨k, rfl⟩)
    · simp
  exact Complex.reCLM.hasSum hpull

private lemma hasSum_norm_sq_dressedMinus_eq_norm_sq_starProjection (p : JCParams)
    (ξ : JCHilbertSpace) :
    HasSum (fun k : ℕ ↦ ‖⟪p.dressedMinus (k + p.thresholdK0), ξ⟫_ℂ‖ ^ 2)
      (‖p.subspace2.starProjection ξ‖ ^ 2) := by
  let P₂ := p.subspace2.starProjection
  have hK : 1 ≤ p.thresholdK0 := by have := p.three_le_thresholdK0; omega
  have hparseval := p.dressedBasis.hasSum_inner_mul_inner (P₂ ξ) (P₂ ξ)
  have hterm : (fun idx : DressedIndex ↦
        ⟪P₂ ξ, p.dressedBasis idx⟫_ℂ * ⟪p.dressedBasis idx, P₂ ξ⟫_ℂ) =
      fun idx : DressedIndex ↦
        match idx with
        | .inl () => 0
        | .inr (.inl _) => 0
        | .inr (.inr m) =>
            if p.thresholdK0 ≤ m + 1 then
              ((‖⟪p.dressedMinus (m + 1), ξ⟫_ℂ‖ ^ 2 : ℝ) : ℂ)
            else 0 := by
    ext idx
    rw [p.dressedBasis_apply idx]
    rcases idx with ⟨⟩ | k | m
    · have hmem : p.dressedVec (.inl ()) ∈ p.subspace3 := p.stateGround_zero_mem_subspace3
      have ho : ⟪p.dressedVec (.inl ()), P₂ ξ⟫_ℂ = 0 := by
        rw [inner_eq_zero_symm]
        exact p.subspace2_orthogonal_subspace3 _ (Submodule.starProjection_apply_mem _ ξ) _ hmem
      simp [ho]
    · have hmem : p.dressedVec (.inr (.inl k)) ∈ p.subspace1 := p.dressedPlus_mem_subspace1 k
      have ho : ⟪p.dressedVec (.inr (.inl k)), P₂ ξ⟫_ℂ = 0 :=
        p.subspace1_orthogonal_subspace2 _ hmem _ (Submodule.starProjection_apply_mem _ ξ)
      simp [ho]
    · by_cases hm : p.thresholdK0 ≤ m + 1
      · simp only [hm, ↓reduceIte]
        have hmem : p.dressedVec (.inr (.inr m)) ∈ p.subspace2 := by
          have heq : p.dressedVec (.inr (.inr m)) =
              p.dressedMinus ((m + 1 - p.thresholdK0) + p.thresholdK0) := by
            change p.dressedMinus (m + 1) = _
            rw [Nat.sub_add_cancel hm]
          rw [heq]
          exact p.dressedMinus_mem_subspace2 _
        have hsym : ⟪p.dressedVec (.inr (.inr m)), P₂ ξ⟫_ℂ = ⟪p.dressedMinus (m + 1), ξ⟫_ℂ := by
          have hs := Submodule.starProjection_isSymmetric p.subspace2
            (p.dressedVec (.inr (.inr m))) ξ
          have hidem := Submodule.starProjection_eq_self_iff.mpr hmem
          have h1 : ⟪p.dressedVec (.inr (.inr m)), P₂ ξ⟫_ℂ =
              ⟪p.dressedVec (.inr (.inr m)), ξ⟫_ℂ := by
            simpa [P₂, hidem] using hs.symm
          exact h1
        have hsym_l : ⟪P₂ ξ, p.dressedVec (.inr (.inr m))⟫_ℂ =
            starRingEnd ℂ ⟪p.dressedMinus (m + 1), ξ⟫_ℂ := by
          rw [← inner_conj_symm, hsym]
        rw [hsym_l, hsym, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      · simp only [hm, ↓reduceIte]
        have hlt : m + 1 < p.thresholdK0 := Nat.lt_of_not_ge hm
        have hmem : p.dressedVec (.inr (.inr m)) ∈ p.subspace3 :=
          p.dressedMinus_mem_subspace3 (Nat.succ_pos m) hlt
        have ho : ⟪p.dressedVec (.inr (.inr m)), P₂ ξ⟫_ℂ = 0 := by
          rw [inner_eq_zero_symm]
          exact p.subspace2_orthogonal_subspace3 _ (Submodule.starProjection_apply_mem _ ξ) _ hmem
        simp [ho]
  have hnorm_cast : ⟪P₂ ξ, P₂ ξ⟫_ℂ = (((‖P₂ ξ‖ ^ 2 : ℝ) : ℂ)) := by
    rw [inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  rw [hterm, hnorm_cast] at hparseval
  let ι : ℕ → DressedIndex := fun k ↦ .inr (.inr (k + p.thresholdK0 - 1))
  have hinj : Function.Injective ι := fun j k h ↦ by
    simp only [ι, Sum.inr.injEq] at h; omega
  have hcomp : (fun k : ℕ ↦ ((‖⟪p.dressedMinus (k + p.thresholdK0), ξ⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) =
      (fun idx : DressedIndex ↦
        match idx with
        | .inl () => 0
        | .inr (.inl _) => 0
        | .inr (.inr m) =>
            if p.thresholdK0 ≤ m + 1 then ((‖⟪p.dressedMinus (m + 1), ξ⟫_ℂ‖ ^ 2 : ℝ) : ℂ)
            else 0) ∘ ι := by
    ext k
    have hk : k + p.thresholdK0 - 1 + 1 = k + p.thresholdK0 := by omega
    have hge : p.thresholdK0 ≤ k + p.thresholdK0 := Nat.le_add_left _ _
    simp [ι, hk, hge]
  have hpull : HasSum (fun k : ℕ ↦ ((‖⟪p.dressedMinus (k + p.thresholdK0), ξ⟫_ℂ‖ ^ 2 : ℝ) : ℂ))
      (((‖P₂ ξ‖ ^ 2 : ℝ) : ℂ)) := by
    rw [hcomp]
    refine (Function.Injective.hasSum_iff hinj ?_).mpr hparseval
    rintro (⟨⟩ | k | m) hm_range
    · simp
    · simp
    · by_cases hge : p.thresholdK0 ≤ m + 1
      · exfalso
        apply hm_range
        refine ⟨m + 1 - p.thresholdK0, ?_⟩
        simp only [ι, Sum.inr.injEq]
        omega
      · simp [hge]
  exact Complex.reCLM.hasSum hpull

/-- Abstract Gazeau–Klauder branch resolution of the squared projection norm over a radial × phase
product measure. -/
private lemma integrable_and_integral_gkBranch
    {τ μ : Measure ℝ} [SigmaFinite τ] [IsProbabilityMeasure μ]
    {w : ℕ → ℝ} (hw_pos : ∀ k, 0 < w k)
    {N : ℝ → ℝ} (hN_cont : Continuous N) (hN_pos : ∀ x, 0 < N x)
    (hsumm_N : ∀ x, Summable (fun k : ℕ ↦ (max x 0) ^ k / w k))
    (hrad : ∀ k : ℕ,
      Integrable (fun x : ℝ ↦ ((max x 0) ^ k / w k) / N x) τ ∧
        ∫ x : ℝ, ((max x 0) ^ k / w k) / N x ∂τ = 1)
    {E : ℕ → ℝ}
    (hphase_zero : ∀ {j k : ℕ}, j ≠ k →
      ∫ y : ℝ, Complex.exp (Complex.I * (((E k - E j) : ℝ) : ℂ) * y) ∂μ = 0)
    {e : ℕ → JCHilbertSpace}
    {ψ : ℝ → ℝ → JCHilbertSpace} (hψ_cont : Continuous (Function.uncurry ψ))
    {ψPart : ℕ → ℝ → ℝ → JCHilbertSpace}
    (hψPart_tendsto : ∀ x y, Tendsto (fun M ↦ ψPart M x y) atTop (𝓝 (ψ x y)))
    (hψPart_norm_le : ∀ M x y, ‖ψPart M x y‖ ≤ 1)
    (hψPart_inner : ∀ M x y (ξ : JCHilbertSpace),
      ⟪ψPart M x y, ξ⟫_ℂ =
        ∑ k ∈ Finset.range M,
          Complex.exp (Complex.I * ((E k : ℝ) : ℂ) * y) *
            ((((Real.sqrt (N x))⁻¹ * ((Real.sqrt (max x 0)) ^ k / Real.sqrt (w k)) : ℝ) : ℂ) *
              ⟪e k, ξ⟫_ℂ))
    (ξ : JCHilbertSpace) {Pξ_norm_sq : ℝ}
    (hhas_e : HasSum (fun k : ℕ ↦ ‖⟪e k, ξ⟫_ℂ‖ ^ 2) Pξ_norm_sq) :
    Integrable (fun z : ℝ × ℝ ↦ ‖⟪ψ z.1 z.2, ξ⟫_ℂ‖ ^ 2) (τ.prod μ) ∧
      ∫ z : ℝ × ℝ, ‖⟪ψ z.1 z.2, ξ⟫_ℂ‖ ^ 2 ∂(τ.prod μ) = Pξ_norm_sq := by
  let c : ℕ → ℝ := fun k ↦ ‖⟪e k, ξ⟫_ℂ‖ ^ 2
  let fk : ℕ → ℝ → ℝ := fun k x ↦ (((max x 0) ^ k / w k) / N x) * c k
  have hfk_nn : ∀ k x, 0 ≤ fk k x := fun k x ↦
    mul_nonneg (div_nonneg (div_nonneg (pow_nonneg (le_max_right x 0) k) (hw_pos k).le)
      (hN_pos x).le) (sq_nonneg _)
  have hfk_cont : ∀ k, Continuous (fk k) := fun k ↦
    ((((continuous_id.max continuous_const).pow k).div_const (w k)).div hN_cont
      fun x ↦ (hN_pos x).ne').mul continuous_const
  have hc_le : ∀ k, c k ≤ Pξ_norm_sq := fun k ↦ by
    rw [← hhas_e.tsum_eq]
    exact hhas_e.summable.le_tsum k fun j _ ↦ sq_nonneg _
  have hfk_summ : ∀ x, Summable (fun k : ℕ ↦ fk k x) := fun x ↦ by
    refine Summable.of_nonneg_of_le (fun k ↦ hfk_nn k x) (fun k ↦ ?_)
      (((hsumm_N x).div_const (N x)).mul_right Pξ_norm_sq)
    exact mul_le_mul_of_nonneg_left (hc_le k)
      (div_nonneg (div_nonneg (pow_nonneg (le_max_right x 0) k) (hw_pos k).le) (hN_pos x).le)
  have hphase_eq : ∀ x : ℝ,
      ∫ y : ℝ, ‖⟪ψ x y, ξ⟫_ℂ‖ ^ 2 ∂μ = ∑' k : ℕ, fk k x := by
    intro x
    let F : ℕ → ℝ → ℝ := fun M y ↦ ‖⟪ψPart M x y, ξ⟫_ℂ‖ ^ 2
    let a : ℕ → ℂ := fun k ↦
      (((Real.sqrt (N x))⁻¹ * ((Real.sqrt (max x 0)) ^ k / Real.sqrt (w k)) : ℝ) : ℂ) *
        ⟪e k, ξ⟫_ℂ
    have ha_norm_sq : ∀ k, (starRingEnd ℂ (a k) * a k) = (fk k x : ℂ) := fun k ↦ by
      dsimp [a, fk, c]
      rw [map_mul, Complex.conj_ofReal]
      have h1 : starRingEnd ℂ ⟪e k, ξ⟫_ℂ * ⟪e k, ξ⟫_ℂ = ((‖⟪e k, ξ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have h2 : ((Real.sqrt (N x))⁻¹ * ((Real.sqrt (max x 0)) ^ k / Real.sqrt (w k))) *
          ((Real.sqrt (N x))⁻¹ * ((Real.sqrt (max x 0)) ^ k / Real.sqrt (w k))) =
          ((max x 0) ^ k / w k) / N x := by
        calc
          ((Real.sqrt (N x))⁻¹ * ((Real.sqrt (max x 0)) ^ k / Real.sqrt (w k))) *
              ((Real.sqrt (N x))⁻¹ * ((Real.sqrt (max x 0)) ^ k / Real.sqrt (w k)))
            = ((Real.sqrt (N x))⁻¹ * (Real.sqrt (N x))⁻¹) *
                (((Real.sqrt (max x 0)) ^ k / Real.sqrt (w k)) *
                  ((Real.sqrt (max x 0)) ^ k / Real.sqrt (w k))) := by ring
          _ = (N x)⁻¹ * ((max x 0) ^ k / w k) := by
                rw [← mul_inv_rev, Real.mul_self_sqrt (hN_pos x).le, div_mul_div_comm,
                  ← pow_add, ← two_mul, pow_mul, Real.sq_sqrt (le_max_right x 0),
                  Real.mul_self_sqrt (hw_pos k).le]
          _ = ((max x 0) ^ k / w k) / N x := inv_mul_eq_div _ _
      calc
        (((Real.sqrt (N x))⁻¹ * ((Real.sqrt (max x 0)) ^ k / Real.sqrt (w k)) : ℝ) : ℂ) *
            (starRingEnd ℂ) ⟪e k, ξ⟫_ℂ *
            ((((Real.sqrt (N x))⁻¹ * ((Real.sqrt (max x 0)) ^ k / Real.sqrt (w k)) : ℝ) : ℂ) *
              ⟪e k, ξ⟫_ℂ)
          = ((((Real.sqrt (N x))⁻¹ * ((Real.sqrt (max x 0)) ^ k / Real.sqrt (w k))) *
              ((Real.sqrt (N x))⁻¹ * ((Real.sqrt (max x 0)) ^ k / Real.sqrt (w k))) : ℝ) : ℂ) *
              (starRingEnd ℂ ⟪e k, ξ⟫_ℂ * ⟪e k, ξ⟫_ℂ) := by push_cast; ring
        _ = ((((max x 0) ^ k / w k) / N x * ‖⟪e k, ξ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
              rw [h2, h1]; push_cast; rfl
    have hFM_cont : ∀ M, Continuous (F M) := fun M ↦ by
      have hlin_cont : Continuous (fun y : ℝ ↦ ⟪ψPart M x y, ξ⟫_ℂ) := by
        rw [funext (fun y ↦ hψPart_inner M x y ξ)]
        refine continuous_sum_finset _ fun k _ ↦ ?_
        exact (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).mul continuous_const
      exact (hlin_cont.norm).pow 2
    have hFM_bound : ∀ M y, ‖F M y‖ ≤ ‖ξ‖ ^ 2 := fun M y ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hle : ‖⟪ψPart M x y, ξ⟫_ℂ‖ ≤ ‖ξ‖ := by
        calc ‖⟪ψPart M x y, ξ⟫_ℂ‖ ≤ ‖ψPart M x y‖ * ‖ξ‖ := norm_inner_le_norm _ _
        _ ≤ 1 * ‖ξ‖ := mul_le_mul_of_nonneg_right (hψPart_norm_le M x y) (norm_nonneg ξ)
        _ = ‖ξ‖ := one_mul _
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hFM_tend : ∀ y, Tendsto (fun M ↦ F M y) atTop (𝓝 (‖⟪ψ x y, ξ⟫_ℂ‖ ^ 2)) :=
      fun y ↦ (((hψPart_tendsto x y).inner tendsto_const_nhds).norm).pow 2
    have hFM_int : ∀ M, ∫ y : ℝ, F M y ∂μ = ∑ k ∈ Finset.range M, fk k x := by
      intro M
      have hcast_int : (∫ y : ℝ, (F M y : ℂ) ∂μ) = ((∫ y : ℝ, F M y ∂μ : ℝ) : ℂ) :=
        integral_ofReal
      have hre : ∫ y : ℝ, F M y ∂μ = (∫ y : ℝ, (F M y : ℂ) ∂μ).re := by
        rw [hcast_int, Complex.ofReal_re]
      rw [hre]
      have hexp_expand : (fun y : ℝ ↦ (F M y : ℂ)) =
          fun y : ℝ ↦ ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M,
            (starRingEnd ℂ (a j) * a k) *
              Complex.exp (Complex.I * (((E k - E j) : ℝ) : ℂ) * y) := by
        ext y
        have hsq : (F M y : ℂ) =
            starRingEnd ℂ ⟪ψPart M x y, ξ⟫_ℂ * ⟪ψPart M x y, ξ⟫_ℂ := by
          dsimp [F]; rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [hsq, hψPart_inner M x y ξ, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_mul]
        have hexp_conj :
            starRingEnd ℂ (Complex.exp (Complex.I * ((E j : ℝ) : ℂ) * y)) =
              Complex.exp (-Complex.I * ((E j : ℝ) : ℂ) * y) := by
          rw [← Complex.exp_conj]
          congr 1; simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
        rw [hexp_conj]
        have hexp_prod :
            Complex.exp (-Complex.I * ((E j : ℝ) : ℂ) * y) *
              Complex.exp (Complex.I * ((E k : ℝ) : ℂ) * y) =
              Complex.exp (Complex.I * (((E k - E j) : ℝ) : ℂ) * y) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        calc
          Complex.exp (-Complex.I * ((E j : ℝ) : ℂ) * y) * (starRingEnd ℂ) (a j) *
              (Complex.exp (Complex.I * ((E k : ℝ) : ℂ) * y) * a k)
            = ((starRingEnd ℂ) (a j) * a k) *
                (Complex.exp (-Complex.I * ((E j : ℝ) : ℂ) * y) *
                  Complex.exp (Complex.I * ((E k : ℝ) : ℂ) * y)) := by ring
          _ = ((starRingEnd ℂ) (a j) * a k) *
                Complex.exp (Complex.I * (((E k - E j) : ℝ) : ℂ) * y) := by rw [hexp_prod]
      have hterm_int : ∀ (j k : ℕ),
          Integrable (fun y : ℝ ↦ (starRingEnd ℂ (a j) * a k) *
            Complex.exp (Complex.I * (((E k - E j) : ℝ) : ℂ) * y)) μ := fun j k ↦ by
        refine Integrable.of_bound
          ((continuous_const.mul (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable)
          ‖starRingEnd ℂ (a j) * a k‖ (ae_of_all _ fun y ↦ ?_)
        rw [norm_mul,
          show Complex.I * (((E k - E j) : ℝ) : ℂ) * y =
            (((E k - E j) * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hinner_sum_int : ∀ j : ℕ,
          Integrable (fun y : ℝ ↦ ∑ k ∈ Finset.range M,
            (starRingEnd ℂ (a j) * a k) *
              Complex.exp (Complex.I * (((E k - E j) : ℝ) : ℂ) * y)) μ := fun j ↦
        integrable_sum_finset _ fun k _ ↦ hterm_int j k
      rw [hexp_expand, integral_sum_finset _ fun j _ ↦ hinner_sum_int j]
      have heval_outer : ∀ j ∈ Finset.range M,
          ∫ y : ℝ, (∑ k ∈ Finset.range M, (starRingEnd ℂ (a j) * a k) *
            Complex.exp (Complex.I * (((E k - E j) : ℝ) : ℂ) * y)) ∂μ =
          (fk j x : ℂ) := by
        intro j hj
        rw [integral_sum_finset _ fun k _ ↦ hterm_int j k]
        have heval_inner : ∀ k ∈ Finset.range M,
            ∫ y : ℝ, (starRingEnd ℂ (a j) * a k) *
              Complex.exp (Complex.I * (((E k - E j) : ℝ) : ℂ) * y) ∂μ =
            if k = j then (fk j x : ℂ) else 0 := by
          intro k _
          rw [integral_const_mul]
          by_cases hkj : k = j
          · subst hkj
            have hprob_one : μ.real Set.univ = 1 := by
              simp [Measure.real]
            simp only [↓reduceIte, sub_self, Complex.ofReal_zero, mul_zero, zero_mul,
              Complex.exp_zero, integral_const, hprob_one, one_smul, mul_one]
            exact ha_norm_sq k
          · simp only [hkj, ↓reduceIte]
            rw [hphase_zero (Ne.symm hkj), mul_zero]
        rw [Finset.sum_congr rfl heval_inner]
        simp [Finset.mem_range.mp hj]
      rw [Finset.sum_congr rfl heval_outer, ← Complex.ofReal_sum, Complex.ofReal_re]
    have hdct := tendsto_integral_of_dominated_convergence (fun _ ↦ ‖ξ‖ ^ 2)
      (fun M ↦ (hFM_cont M).aestronglyMeasurable) (integrable_const (μ := μ) (‖ξ‖ ^ 2))
      (fun M ↦ ae_of_all _ (hFM_bound M)) (ae_of_all _ hFM_tend)
    simp_rw [hFM_int] at hdct
    exact tendsto_nhds_unique hdct (hfk_summ x).hasSum.tendsto_sum_nat
  let g : ℝ × ℝ → ℝ := fun z ↦ ‖⟪ψ z.1 z.2, ξ⟫_ℂ‖ ^ 2
  have hg_cont : Continuous g := ((hψ_cont.inner continuous_const).norm).pow 2
  have hg_int_y : ∀ x : ℝ, Integrable (fun y : ℝ ↦ g (x, y)) μ := fun x ↦ by
    refine Integrable.of_bound
      ((hg_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (‖ξ‖ ^ 2) (ae_of_all _ fun y ↦ ?_)
    change ‖‖⟪ψ x y, ξ⟫_ℂ‖ ^ 2‖ ≤ ‖ξ‖ ^ 2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hψ_le : ‖ψ x y‖ ≤ 1 :=
      le_of_tendsto ((hψPart_tendsto x y).norm) (Filter.Eventually.of_forall (hψPart_norm_le · x y))
    have hle : ‖⟪ψ x y, ξ⟫_ℂ‖ ≤ ‖ξ‖ := by
      calc ‖⟪ψ x y, ξ⟫_ℂ‖ ≤ ‖ψ x y‖ * ‖ξ‖ := norm_inner_le_norm _ _
      _ ≤ 1 * ‖ξ‖ := mul_le_mul_of_nonneg_right hψ_le (norm_nonneg ξ)
      _ = ‖ξ‖ := one_mul _
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have htsum_lint : ∫⁻ x : ℝ, ENNReal.ofReal (∑' k : ℕ, fk k x) ∂τ =
      ENNReal.ofReal Pξ_norm_sq := by
    let fkE : ℕ → ℝ → ℝ≥0∞ := fun k x ↦ ENNReal.ofReal (fk k x)
    have hofReal_tsum : ∀ x : ℝ,
        ENNReal.ofReal (∑' k : ℕ, fk k x) = ∑' k : ℕ, fkE k x := fun x ↦
      ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hfk_nn k x) (hfk_summ x)
    simp_rw [hofReal_tsum]
    have hlint := lintegral_tsum (μ := τ) (f := fkE) fun k ↦
      (ENNReal.measurable_ofReal.comp (hfk_cont k).measurable).aemeasurable
    rw [hlint]
    have hterm_lint : ∀ k : ℕ, ∫⁻ x : ℝ, fkE k x ∂τ = ENNReal.ofReal (c k) := by
      intro k
      have hfk_int : Integrable (fk k) τ := ((hrad k).1).mul_const (c k)
      dsimp [fkE]
      rw [← ofReal_integral_eq_lintegral_ofReal hfk_int (ae_of_all _ (hfk_nn k))]
      dsimp [fk]
      rw [integral_mul_const, (hrad k).2, one_mul]
    simp_rw [hterm_lint]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ sq_nonneg _) hhas_e.summable, hhas_e.tsum_eq]
  have htsum_meas : AEStronglyMeasurable (fun x : ℝ ↦ ∑' k : ℕ, fk k x) τ := by
    rw [← funext hphase_eq]
    exact hg_cont.aestronglyMeasurable.integral_prod_right'
  have htsum_int : Integrable (fun x : ℝ ↦ ∑' k : ℕ, fk k x) τ := by
    refine ⟨htsum_meas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ tsum_nonneg fun k ↦ hfk_nn k x),
      htsum_lint]
    exact ENNReal.ofReal_lt_top
  have hg_prod_int : Integrable g (τ.prod μ) := by
    rw [integrable_prod_iff hg_cont.aestronglyMeasurable]
    refine ⟨ae_of_all _ hg_int_y, ?_⟩
    have hnorm_g : (fun x : ℝ ↦ ∫ y : ℝ, ‖g (x, y)‖ ∂μ) = fun x : ℝ ↦ ∑' k : ℕ, fk k x := by
      ext x
      have hnn : (fun y : ℝ ↦ ‖g (x, y)‖) = fun y : ℝ ↦ g (x, y) := by
        ext y; exact Real.norm_of_nonneg (sq_nonneg _)
      rw [hnn]
      exact hphase_eq x
    rw [hnorm_g]
    exact htsum_int
  refine ⟨hg_prod_int, ?_⟩
  change ∫ z : ℝ × ℝ, g z ∂(τ.prod μ) = Pξ_norm_sq
  rw [integral_prod g hg_prod_int]
  simp_rw [show ∀ x : ℝ, (∫ y : ℝ, g (x, y) ∂μ) = ∑' k : ℕ, fk k x from hphase_eq]
  have hnn_tsum : 0 ≤ ∫ x : ℝ, (∑' k : ℕ, fk k x) ∂τ :=
    integral_nonneg fun x ↦ tsum_nonneg fun k ↦ hfk_nn k x
  have hP_nn : 0 ≤ Pξ_norm_sq := hhas_e.nonneg fun k ↦ sq_nonneg _
  have hofReal_eq : ENNReal.ofReal (∫ x : ℝ, (∑' k : ℕ, fk k x) ∂τ) =
      ENNReal.ofReal Pξ_norm_sq := by
    rw [ofReal_integral_eq_lintegral_ofReal htsum_int
      (ae_of_all _ fun x ↦ tsum_nonneg fun k ↦ hfk_nn k x), htsum_lint]
  rw [← ENNReal.toReal_ofReal hnn_tsum, hofReal_eq, ENNReal.toReal_ofReal hP_nn]

/-- Resolution of `P₁` on `jcMeasure1`: `z ↦ ‖⟪|J, z.1, z.2⟩, ξ⟫‖²` is `jcMeasure1`-integrable and
integrates to `‖P₁ ξ‖²`. -/
theorem integrable_and_integral_norm_sq_gkState1 (p : JCParams) (ξ : JCHilbertSpace) :
    Integrable (fun z : ℝ × ℝ ↦ ‖⟪p.gkState1 z.1 z.2, ξ⟫_ℂ‖ ^ 2) p.jcMeasure1 ∧
      ∫ z : ℝ × ℝ, ‖⟪p.gkState1 z.1 z.2, ξ⟫_ℂ‖ ^ 2 ∂p.jcMeasure1 =
        ‖p.subspace1.starProjection ξ‖ ^ 2 := by
  rw [p.jcMeasure1_def]
  refine integrable_and_integral_gkBranch
    p.gkWeight1_pos p.continuous_gkNormSq1 p.gkNormSq1_pos p.summable_gkNormSeries1
    p.integrable_and_integral_gkRadialMeasure1
    (E := fun k ↦ p.energyPlus (k + 1))
    (fun {j k} hjk ↦ p.integral_exp_jcPhaseMeasure_eq_zero
      (p.spectralGap_le_abs_energyPlus_sub (Ne.symm hjk)))
    (e := fun k ↦ p.dressedPlus (k + 1))
    p.continuous_gkState1 p.tendsto_gkState1Partial p.norm_gkState1Partial_le_one
    (fun M x y ζ ↦ ?_) ξ (p.hasSum_norm_sq_dressedPlus_eq_norm_sq_starProjection ξ)
  rw [p.gkState1Partial_def, inner_smul_left, Complex.conj_ofReal, sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [p.gkTerm1_def, inner_smul_left, map_mul, Complex.conj_ofReal]
  have hexp :
      starRingEnd ℂ (Complex.exp (-Complex.I * ((p.energyPlus (k + 1) : ℝ) : ℂ) * y)) =
        Complex.exp (Complex.I * ((p.energyPlus (k + 1) : ℝ) : ℂ) * y) := by
    rw [← Complex.exp_conj]; congr 1; simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
  rw [hexp]; push_cast; ring

/-- Resolution of `P₂` on `jcMeasure2`: `z ↦ ‖⟪|S, z.1, z.2⟩, ξ⟫‖²` is `jcMeasure2`-integrable and
integrates to `‖P₂ ξ‖²`. -/
theorem integrable_and_integral_norm_sq_gkState2 (p : JCParams) (ξ : JCHilbertSpace) :
    Integrable (fun z : ℝ × ℝ ↦ ‖⟪p.gkState2 z.1 z.2, ξ⟫_ℂ‖ ^ 2) p.jcMeasure2 ∧
      ∫ z : ℝ × ℝ, ‖⟪p.gkState2 z.1 z.2, ξ⟫_ℂ‖ ^ 2 ∂p.jcMeasure2 =
        ‖p.subspace2.starProjection ξ‖ ^ 2 := by
  rw [p.jcMeasure2_def]
  refine integrable_and_integral_gkBranch
    p.gkWeight2_pos p.continuous_gkNormSq2 p.gkNormSq2_pos p.summable_gkNormSeries2
    p.integrable_and_integral_gkRadialMeasure2
    (E := fun k ↦ p.energyMinus (k + p.thresholdK0))
    (fun {j k} hjk ↦ p.integral_exp_jcPhaseMeasure_eq_zero
      (p.spectralGap_le_abs_energyMinus_sub (Ne.symm hjk)))
    (e := fun k ↦ p.dressedMinus (k + p.thresholdK0))
    p.continuous_gkState2 p.tendsto_gkState2Partial p.norm_gkState2Partial_le_one
    (fun M x y ζ ↦ ?_) ξ (p.hasSum_norm_sq_dressedMinus_eq_norm_sq_starProjection ξ)
  rw [p.gkState2Partial_def, inner_smul_left, Complex.conj_ofReal, sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [p.gkTerm2_def, inner_smul_left, map_mul, Complex.conj_ofReal]
  have hexp :
      starRingEnd ℂ
          (Complex.exp (-Complex.I * ((p.energyMinus (k + p.thresholdK0) : ℝ) : ℂ) * y)) =
        Complex.exp (Complex.I * ((p.energyMinus (k + p.thresholdK0) : ℝ) : ℂ) * y) := by
    rw [← Complex.exp_conj]; congr 1; simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
  rw [hexp]; push_cast; ring

end BranchResolutions

section POVMAndChannels

/-- Operator-valued POVM density `P : JCOutcomeSpace → (JCHilbertSpace →L[ℂ] JCHilbertSpace)` of
`M = M₁ ⊕ M₂ ⊕ M₃`:
- `.inl (x, y) ↦ |J, x, y⟩⟨J, x, y|`,
- `.inr (.inl (x, y)) ↦ |S, x, y⟩⟨S, x, y|`,
- `.inr (.inr ()) ↦ P₃`. -/
def jcPOVMDensity (p : JCParams) :
    JCOutcomeSpace → (JCHilbertSpace →L[ℂ] JCHilbertSpace)
  | .inl (x, y) => InnerProductSpace.rankOne ℂ (p.gkState1 x y) (p.gkState1 x y)
  | .inr (.inl (x, y)) => InnerProductSpace.rankOne ℂ (p.gkState2 x y) (p.gkState2 x y)
  | .inr (.inr ()) => p.subspace3.starProjection

@[simp]
theorem jcPOVMDensity_inl (p : JCParams) (x y : ℝ) :
    p.jcPOVMDensity (.inl (x, y)) =
      InnerProductSpace.rankOne ℂ (p.gkState1 x y) (p.gkState1 x y) := rfl

@[simp]
theorem jcPOVMDensity_inr_inl (p : JCParams) (x y : ℝ) :
    p.jcPOVMDensity (.inr (.inl (x, y))) =
      InnerProductSpace.rankOne ℂ (p.gkState2 x y) (p.gkState2 x y) := rfl

@[simp]
theorem jcPOVMDensity_inr_inr (p : JCParams) :
    p.jcPOVMDensity (.inr (.inr ())) = p.subspace3.starProjection := rfl

private lemma inner_starProjection_self (K : Submodule ℂ JCHilbertSpace)
    [K.HasOrthogonalProjection] (ξ : JCHilbertSpace) :
    ⟪ξ, K.starProjection ξ⟫_ℂ = ((‖K.starProjection ξ‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : ⟪ξ, K.starProjection ξ⟫_ℂ = ⟪K.starProjection ξ, K.starProjection ξ⟫_ℂ := by
    have hsym := Submodule.starProjection_isSymmetric K ξ (K.starProjection ξ)
    have hidem : K.starProjection (K.starProjection ξ) = K.starProjection ξ :=
      Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem K ξ)
    simpa [hidem] using hsym.symm
  rw [h1, inner_self_eq_norm_sq_to_K]
  push_cast; rfl

private lemma isPositive_starProjection_subspace (K : Submodule ℂ JCHilbertSpace)
    [K.HasOrthogonalProjection] : K.starProjection.IsPositive := by
  refine ⟨Submodule.starProjection_isSymmetric K, fun ξ ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply]
  have h1 : ⟪K.starProjection ξ, ξ⟫_ℂ = ((‖K.starProjection ξ‖ ^ 2 : ℝ) : ℂ) := by
    have hsym := Submodule.starProjection_isSymmetric K (K.starProjection ξ) ξ
    have hidem : K.starProjection (K.starProjection ξ) = K.starProjection ξ :=
      Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem K ξ)
    have h2 : ⟪K.starProjection ξ, ξ⟫_ℂ = ⟪K.starProjection ξ, K.starProjection ξ⟫_ℂ := by
      simpa [hidem] using hsym
    rw [h2, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  rw [h1, RCLike.re_to_complex, Complex.ofReal_re]
  exact sq_nonneg _

private lemma inner_rankOne_self_eq_norm_sq (ψ ξ : JCHilbertSpace) :
    ⟪ξ, InnerProductSpace.rankOne ℂ ψ ψ ξ⟫_ℂ = ((‖⟪ψ, ξ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  rw [InnerProductSpace.inner_right_rankOne_apply, ← inner_conj_symm ξ ψ,
    Complex.conj_mul']
  push_cast; rfl

/-- Continuity of `jcPOVMDensity` on `JCOutcomeSpace = ℝ² ⊕ ℝ² ⊕ Unit`. -/
theorem continuous_jcPOVMDensity (p : JCParams) : Continuous p.jcPOVMDensity := by
  have hc1 : Continuous (fun z : ℝ × ℝ ↦ p.jcPOVMDensity (.inl z)) :=
    continuous_rankOne_self.comp p.continuous_gkState1
  have hc2 : Continuous (fun z : ℝ × ℝ ↦ p.jcPOVMDensity (.inr (.inl z))) :=
    continuous_rankOne_self.comp p.continuous_gkState2
  have hc3 : Continuous (fun u : Unit ↦ p.jcPOVMDensity (.inr (.inr u))) :=
    continuous_const
  have hsum : p.jcPOVMDensity =
      Sum.elim (fun z : ℝ × ℝ ↦ p.jcPOVMDensity (.inl z))
        (Sum.elim (fun z : ℝ × ℝ ↦ p.jcPOVMDensity (.inr (.inl z)))
          (fun u : Unit ↦ p.jcPOVMDensity (.inr (.inr u)))) := by
    ext (z | z | ⟨⟩) <;> rfl
  rw [hsum]
  exact hc1.sumElim (hc2.sumElim hc3)

/-- Almost-everywhere strong measurability of `jcPOVMDensity` on
`(JCOutcomeSpace, jcOutcomeMeasure)`. -/
theorem aestronglyMeasurable_jcPOVMDensity (p : JCParams) :
    AEStronglyMeasurable p.jcPOVMDensity p.jcOutcomeMeasure := by
  rw [p.jcOutcomeMeasure_def, aestronglyMeasurable_add_measure_iff,
    aestronglyMeasurable_add_measure_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [MeasurableEmbedding.inl.aestronglyMeasurable_map_iff]
    exact (continuous_rankOne_self.comp p.continuous_gkState1).aestronglyMeasurable
  · rw [MeasurableEmbedding.inr.aestronglyMeasurable_map_iff,
      MeasurableEmbedding.inl.aestronglyMeasurable_map_iff]
    exact (continuous_rankOne_self.comp p.continuous_gkState2).aestronglyMeasurable
  · rw [MeasurableEmbedding.inr.aestronglyMeasurable_map_iff,
      MeasurableEmbedding.inr.aestronglyMeasurable_map_iff]
    exact aestronglyMeasurable_const

/-- Pointwise positivity `(jcPOVMDensity ω).IsPositive` for all `ω ∈ JCOutcomeSpace`. -/
theorem isPositive_jcPOVMDensity (p : JCParams) (ω : JCOutcomeSpace) :
    (p.jcPOVMDensity ω).IsPositive := by
  rcases ω with ⟨x, y⟩ | ⟨x, y⟩ | ⟨⟩
  · exact InnerProductSpace.isPositive_rankOne_self _
  · exact InnerProductSpace.isPositive_rankOne_self _
  · exact isPositive_starProjection_subspace p.subspace3

/-- Diagonal matrix element integrability and resolution of the identity on `jcOutcomeMeasure`:
`∫ ω, ⟪ξ, jcPOVMDensity ω ξ⟫ ∂jcOutcomeMeasure = ⟪ξ, ξ⟫`. -/
theorem integrable_and_integral_inner_jcPOVMDensity (p : JCParams) (ξ : JCHilbertSpace) :
    Integrable (fun ω ↦ ⟪ξ, p.jcPOVMDensity ω ξ⟫_ℂ) p.jcOutcomeMeasure ∧
      ∫ ω, ⟪ξ, p.jcPOVMDensity ω ξ⟫_ℂ ∂p.jcOutcomeMeasure = ⟪ξ, ξ⟫_ℂ := by
  let φ : JCOutcomeSpace → ℂ := fun ω ↦ ⟪ξ, p.jcPOVMDensity ω ξ⟫_ℂ
  let inl₁ : ℝ × ℝ → JCOutcomeSpace := Sum.inl
  let inl₂ : ℝ × ℝ → (ℝ × ℝ) ⊕ Unit := Sum.inl
  let inr₂ : Unit → (ℝ × ℝ) ⊕ Unit := Sum.inr
  let inr₁ : (ℝ × ℝ) ⊕ Unit → JCOutcomeSpace := Sum.inr
  let μ₁ := p.jcMeasure1.map inl₁
  let μ₂ := (p.jcMeasure2.map inl₂).map inr₁
  let μ₃ := ((Measure.dirac () : Measure Unit).map inr₂).map inr₁
  have heval_cont : Continuous (fun T : JCHilbertSpace →L[ℂ] JCHilbertSpace ↦ ⟪ξ, T ξ⟫_ℂ) :=
    continuous_const.inner (continuous_id.clm_apply continuous_const)
  have hφ_asm : AEStronglyMeasurable φ p.jcOutcomeMeasure :=
    heval_cont.comp_aestronglyMeasurable p.aestronglyMeasurable_jcPOVMDensity
  have hφ_asm123 := hφ_asm
  rw [p.jcOutcomeMeasure_def, aestronglyMeasurable_add_measure_iff,
    aestronglyMeasurable_add_measure_iff] at hφ_asm123
  obtain ⟨⟨hφ_asm1, hφ_asm2⟩, hφ_asm3⟩ := hφ_asm123
  have hφ_asm2' : AEStronglyMeasurable (φ ∘ inr₁) (p.jcMeasure2.map inl₂) :=
    (MeasurableEmbedding.inr.aestronglyMeasurable_map_iff).mp hφ_asm2
  have hφ_asm3' : AEStronglyMeasurable (φ ∘ inr₁)
      ((Measure.dirac () : Measure Unit).map inr₂) :=
    (MeasurableEmbedding.inr.aestronglyMeasurable_map_iff).mp hφ_asm3
  obtain ⟨hint1_re, hval1_re⟩ := p.integrable_and_integral_norm_sq_gkState1 ξ
  obtain ⟨hint2_re, hval2_re⟩ := p.integrable_and_integral_norm_sq_gkState2 ξ
  have hcomp1 : (φ ∘ inl₁) =
      fun z : ℝ × ℝ ↦ ((‖⟪p.gkState1 z.1 z.2, ξ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    ext ⟨x, y⟩
    exact inner_rankOne_self_eq_norm_sq (p.gkState1 x y) ξ
  have hcomp2 : ((φ ∘ inr₁) ∘ inl₂) =
      fun z : ℝ × ℝ ↦ ((‖⟪p.gkState2 z.1 z.2, ξ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    ext ⟨x, y⟩
    exact inner_rankOne_self_eq_norm_sq (p.gkState2 x y) ξ
  have hint1 : Integrable φ μ₁ := by
    dsimp [μ₁]
    rw [integrable_map_measure hφ_asm1 measurable_inl.aemeasurable, hcomp1]
    exact hint1_re.ofReal
  have hint2 : Integrable φ μ₂ := by
    dsimp [μ₂]
    rw [integrable_map_measure hφ_asm2 measurable_inr.aemeasurable]
    change Integrable (φ ∘ inr₁) (p.jcMeasure2.map inl₂)
    rw [integrable_map_measure hφ_asm2' measurable_inl.aemeasurable, hcomp2]
    exact hint2_re.ofReal
  have hint3 : Integrable φ μ₃ := by
    dsimp [μ₃]
    rw [integrable_map_measure hφ_asm3 measurable_inr.aemeasurable]
    change Integrable (φ ∘ inr₁) ((Measure.dirac () : Measure Unit).map inr₂)
    rw [integrable_map_measure hφ_asm3' measurable_inr.aemeasurable]
    have hconst : ((φ ∘ inr₁) ∘ inr₂) = fun _ : Unit ↦ φ (.inr (.inr ())) := by
      ext ⟨⟩; rfl
    rw [hconst]
    exact integrable_const _
  have hint_total : Integrable φ p.jcOutcomeMeasure := by
    rw [p.jcOutcomeMeasure_def]
    exact (hint1.add_measure hint2).add_measure hint3
  refine ⟨hint_total, ?_⟩
  change ∫ ω, φ ω ∂p.jcOutcomeMeasure = ⟪ξ, ξ⟫_ℂ
  rw [p.jcOutcomeMeasure_def, integral_add_measure (hint1.add_measure hint2) hint3,
    integral_add_measure hint1 hint2]
  have hev1 : ∫ ω, φ ω ∂μ₁ = ⟪ξ, p.subspace1.starProjection ξ⟫_ℂ := by
    dsimp [μ₁]
    rw [integral_map measurable_inl.aemeasurable hφ_asm1]
    change ∫ z : ℝ × ℝ, (φ ∘ inl₁) z ∂p.jcMeasure1 = _
    rw [hcomp1]
    have hcast : (∫ z : ℝ × ℝ, ((‖⟪p.gkState1 z.1 z.2, ξ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) ∂p.jcMeasure1) =
        ((∫ z : ℝ × ℝ, ‖⟪p.gkState1 z.1 z.2, ξ⟫_ℂ‖ ^ 2 ∂p.jcMeasure1 : ℝ) : ℂ) :=
      integral_ofReal
    rw [hcast, hval1_re, inner_starProjection_self]
  have hev2 : ∫ ω, φ ω ∂μ₂ = ⟪ξ, p.subspace2.starProjection ξ⟫_ℂ := by
    dsimp [μ₂]
    rw [integral_map measurable_inr.aemeasurable hφ_asm2]
    change ∫ w : (ℝ × ℝ) ⊕ Unit, (φ ∘ inr₁) w ∂(p.jcMeasure2.map inl₂) = _
    rw [integral_map measurable_inl.aemeasurable hφ_asm2']
    change ∫ z : ℝ × ℝ, ((φ ∘ inr₁) ∘ inl₂) z ∂p.jcMeasure2 = _
    rw [hcomp2]
    have hcast : (∫ z : ℝ × ℝ, ((‖⟪p.gkState2 z.1 z.2, ξ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) ∂p.jcMeasure2) =
        ((∫ z : ℝ × ℝ, ‖⟪p.gkState2 z.1 z.2, ξ⟫_ℂ‖ ^ 2 ∂p.jcMeasure2 : ℝ) : ℂ) :=
      integral_ofReal
    rw [hcast, hval2_re, inner_starProjection_self]
  have hev3 : ∫ ω, φ ω ∂μ₃ = ⟪ξ, p.subspace3.starProjection ξ⟫_ℂ := by
    dsimp [μ₃]
    rw [integral_map measurable_inr.aemeasurable hφ_asm3]
    change ∫ w : (ℝ × ℝ) ⊕ Unit, (φ ∘ inr₁) w ∂((Measure.dirac () : Measure Unit).map inr₂) = _
    rw [integral_map measurable_inr.aemeasurable hφ_asm3', integral_dirac]
    rfl
  rw [hev1, hev2, hev3, ← inner_add_right, ← inner_add_right,
    ← add_apply, ← add_apply, p.starProjection_add_subspaces, ContinuousLinearMap.id_apply]

/-- Gazeau–Klauder operator-valued POVM `M = M₁ ⊕ M₂ ⊕ M₃` on `JCHilbertSpace` over
`(JCOutcomeSpace, jcOutcomeMeasure)`. -/
def jcPOVM (p : JCParams) : OperatorDensityPOVM JCHilbertSpace p.jcOutcomeMeasure where
  density := p.jcPOVMDensity
  isPositive := p.isPositive_jcPOVMDensity
  aestronglyMeasurable := p.aestronglyMeasurable_jcPOVMDensity
  integrable_inner_self ξ := (p.integrable_and_integral_inner_jcPOVMDensity ξ).1
  integral_inner_self ξ := (p.integrable_and_integral_inner_jcPOVMDensity ξ).2

@[simp]
theorem jcPOVM_apply (p : JCParams) (ω : JCOutcomeSpace) :
    p.jcPOVM ω = p.jcPOVMDensity ω := rfl

/-- Upper-branch component POVM `M₁` on `(ℝ × ℝ, jcMeasure1)`. -/
def jcBranchMeasure1 (p : JCParams) (B : Set (ℝ × ℝ)) :
    JCHilbertSpace →L[ℂ] JCHilbertSpace :=
  p.jcPOVM.measure (Sum.inl '' B)

/-- Lower-branch component POVM `M₂` on `(ℝ × ℝ, jcMeasure2)`. -/
def jcBranchMeasure2 (p : JCParams) (B : Set (ℝ × ℝ)) :
    JCHilbertSpace →L[ℂ] JCHilbertSpace :=
  p.jcPOVM.measure (Sum.inr '' (Sum.inl '' B))

/-- Discrete code-subspace component POVM `M₃` on `Unit` (`M₃(∅) = 0`, `M₃({pt}) = P₃`). -/
def jcBranchMeasure3 (p : JCParams) (B : Set Unit) :
    JCHilbertSpace →L[ℂ] JCHilbertSpace :=
  p.jcPOVM.measure (Sum.inr '' (Sum.inr '' B))

/-- Direct-sum decomposition `M(B) = M₁(inl ⁻¹' B) + M₂(inl ⁻¹' (inr ⁻¹' B)) +
M₃(inr ⁻¹' (inr ⁻¹' B))` for every measurable set `B ⊆ JCOutcomeSpace`. -/
theorem jcPOVM_measure_decomp (p : JCParams) {B : Set JCOutcomeSpace} (hB : MeasurableSet B) :
    p.jcPOVM.measure B =
      p.jcBranchMeasure1 (Sum.inl ⁻¹' B) +
        p.jcBranchMeasure2 (Sum.inl ⁻¹' (Sum.inr ⁻¹' B)) +
        p.jcBranchMeasure3 (Sum.inr ⁻¹' (Sum.inr ⁻¹' B)) := by
  let B₁ : Set JCOutcomeSpace := Sum.inl '' (Sum.inl ⁻¹' B)
  let B₂ : Set JCOutcomeSpace := Sum.inr '' (Sum.inl '' (Sum.inl ⁻¹' (Sum.inr ⁻¹' B)))
  let B₃ : Set JCOutcomeSpace := Sum.inr '' (Sum.inr '' (Sum.inr ⁻¹' (Sum.inr ⁻¹' B)))
  have hB₁ : MeasurableSet B₁ :=
    MeasurableEmbedding.inl.measurableSet_image.mpr (measurable_inl hB)
  have hB₂ : MeasurableSet B₂ :=
    MeasurableEmbedding.inr.measurableSet_image.mpr
      (MeasurableEmbedding.inl.measurableSet_image.mpr (measurable_inl (measurable_inr hB)))
  have hB₃ : MeasurableSet B₃ :=
    MeasurableEmbedding.inr.measurableSet_image.mpr
      (MeasurableEmbedding.inr.measurableSet_image.mpr (measurable_inr (measurable_inr hB)))
  have hdisj12 : Disjoint B₁ B₂ := by
    rw [Set.disjoint_left]
    rintro ω ⟨_, _, rfl⟩ ⟨_, _, heq⟩
    exact nomatch heq
  have hdisj12_3 : Disjoint (B₁ ∪ B₂) B₃ := by
    rw [Set.disjoint_left]
    rintro ω h12 ⟨_, ⟨_, _, rfl⟩, rfl⟩
    rcases h12 with ⟨_, _, heq⟩ | ⟨_, ⟨_, _, rfl⟩, heq⟩
    · exact nomatch heq
    · exact nomatch heq
  have hunion : B = B₁ ∪ B₂ ∪ B₃ := by
    ext ω
    rcases ω with z | z | ⟨⟩
    · constructor
      · intro hz; exact Or.inl (Or.inl ⟨z, hz, rfl⟩)
      · rintro ((⟨w, hw, hwz⟩ | ⟨_, _, hwz⟩) | ⟨_, _, hwz⟩)
        · cases hwz; exact hw
        · exact nomatch hwz
        · exact nomatch hwz
    · constructor
      · intro hz; exact Or.inl (Or.inr ⟨.inl z, ⟨z, hz, rfl⟩, rfl⟩)
      · rintro ((⟨_, _, hwz⟩ | ⟨_, ⟨w, hw, rfl⟩, hwz⟩) | ⟨_, ⟨_, _, rfl⟩, hwz⟩)
        · exact nomatch hwz
        · cases hwz; exact hw
        · exact nomatch hwz
    · constructor
      · intro hu; exact Or.inr ⟨.inr (), ⟨(), hu, rfl⟩, rfl⟩
      · rintro ((⟨_, _, hwz⟩ | ⟨_, ⟨_, _, rfl⟩, hwz⟩) | ⟨_, ⟨⟨⟩, hw, rfl⟩, _⟩)
        · exact nomatch hwz
        · exact nomatch hwz
        · exact hw
  change p.jcPOVM.measure B =
    p.jcPOVM.measure B₁ + p.jcPOVM.measure B₂ + p.jcPOVM.measure B₃
  rw [hunion, p.jcPOVM.measure_union (hB₁.union hB₂) hB₃ hdisj12_3,
    p.jcPOVM.measure_union hB₁ hB₂ hdisj12]

/-- Empty-set evaluation `M₃(∅) = 0`. -/
@[simp]
theorem jcBranchMeasure3_empty (p : JCParams) :
    p.jcBranchMeasure3 ∅ = 0 := by
  simp [jcBranchMeasure3, p.jcPOVM.measure_empty]

/-- Singleton evaluation `M₃({()}) = P₃`. -/
theorem jcPOVM_measure_branch3_singleton (p : JCParams) :
    p.jcBranchMeasure3 {()} = p.subspace3.starProjection := by
  let inl₁ : ℝ × ℝ → JCOutcomeSpace := Sum.inl
  let inl₂ : ℝ × ℝ → (ℝ × ℝ) ⊕ Unit := Sum.inl
  let inr₂ : Unit → (ℝ × ℝ) ⊕ Unit := Sum.inr
  let inr₁ : (ℝ × ℝ) ⊕ Unit → JCOutcomeSpace := Sum.inr
  let S : Set JCOutcomeSpace := {.inr (.inr ())}
  have hS_eq : (inr₁ '' (inr₂ '' ({()} : Set Unit)) : Set JCOutcomeSpace) = S := by
    ext ω; simp [S, inr₁, inr₂]
  have hSm : MeasurableSet S := by
    rw [← hS_eq]
    exact MeasurableEmbedding.inr.measurableSet_image.mpr
      (MeasurableEmbedding.inr.measurableSet_image.mpr (MeasurableSet.singleton ()))
  rw [jcBranchMeasure3]
  change p.jcPOVM.measure (inr₁ '' (inr₂ '' ({()} : Set Unit))) = _
  rw [hS_eq]
  ext η
  refine ext_inner_left ℂ fun ξ ↦ ?_
  rw [p.jcPOVM.inner_measure hSm]
  let ψ : JCOutcomeSpace → ℂ := fun ω ↦ ⟪ξ, p.jcPOVMDensity ω η⟫_ℂ
  let μ₁ := p.jcMeasure1.map inl₁
  let μ₂ := (p.jcMeasure2.map inl₂).map inr₁
  let μ₃ := ((Measure.dirac () : Measure Unit).map inr₂).map inr₁
  have hμ_eq : p.jcOutcomeMeasure = μ₁ + μ₂ + μ₃ := p.jcOutcomeMeasure_def
  have hψ_int : Integrable ψ (μ₁ + μ₂ + μ₃) := hμ_eq ▸ p.jcPOVM.integrable_inner ξ η
  have h12 : Integrable ψ (μ₁ + μ₂) := (integrable_add_measure.mp hψ_int).1
  have h3 : Integrable ψ μ₃ := (integrable_add_measure.mp hψ_int).2
  have h1 : Integrable ψ μ₁ := (integrable_add_measure.mp h12).1
  have h2 : Integrable ψ μ₂ := (integrable_add_measure.mp h12).2
  change ∫ ω in S, ψ ω ∂p.jcOutcomeMeasure = ⟪ξ, p.subspace3.starProjection η⟫_ℂ
  have h12_on : Integrable ψ (μ₁.restrict S + μ₂.restrict S) :=
    Integrable.add_measure h1.integrableOn h2.integrableOn
  rw [hμ_eq, Measure.restrict_add, Measure.restrict_add,
    integral_add_measure h12_on h3.integrableOn,
    integral_add_measure h1.integrableOn h2.integrableOn]
  have hμ1S : μ₁ S = 0 := by
    dsimp [μ₁]; rw [Measure.map_apply measurable_inl hSm]
    have hpre1 : inl₁ ⁻¹' S = ∅ := by ext x; simp [S, inl₁]
    rw [hpre1, measure_empty]
  have hμ2S : μ₂ S = 0 := by
    dsimp [μ₂]; rw [Measure.map_apply measurable_inr hSm,
      Measure.map_apply measurable_inl (measurable_inr hSm)]
    have hpre2 : inl₂ ⁻¹' (inr₁ ⁻¹' S) = ∅ := by ext x; simp [S, inl₂, inr₁]
    rw [hpre2, measure_empty]
  rw [Measure.restrict_eq_zero.mpr hμ1S, Measure.restrict_eq_zero.mpr hμ2S,
    integral_zero_measure, zero_add, zero_add]
  dsimp [μ₃]
  rw [MeasurableEmbedding.inr.setIntegral_map, MeasurableEmbedding.inr.setIntegral_map]
  have hpre : inr₂ ⁻¹' (inr₁ ⁻¹' S) = Set.univ := by ext ⟨⟩; simp [S, inr₁, inr₂]
  rw [hpre, Measure.restrict_univ, integral_dirac]
  rfl

/-- Total upper-branch projection `M₁(ℝ²) = P₁`. -/
theorem jcPOVM_measure_branch1_univ (p : JCParams) :
    p.jcBranchMeasure1 Set.univ = p.subspace1.starProjection := by
  let inl₁ : ℝ × ℝ → JCOutcomeSpace := Sum.inl
  let inl₂ : ℝ × ℝ → (ℝ × ℝ) ⊕ Unit := Sum.inl
  let inr₂ : Unit → (ℝ × ℝ) ⊕ Unit := Sum.inr
  let inr₁ : (ℝ × ℝ) ⊕ Unit → JCOutcomeSpace := Sum.inr
  let S : Set JCOutcomeSpace := Set.range inl₁
  have hS_eq : (inl₁ '' (Set.univ : Set (ℝ × ℝ)) : Set JCOutcomeSpace) = S := Set.image_univ
  have hSm : MeasurableSet S := MeasurableEmbedding.inl.measurableSet_range
  rw [jcBranchMeasure1]
  change p.jcPOVM.measure (inl₁ '' Set.univ) = _
  rw [hS_eq]
  refine ext_inner_self_of_isSymmetric
    (p.jcPOVM.isPositive_measure S).1 (Submodule.starProjection_isSymmetric p.subspace1)
    fun ξ ↦ ?_
  rw [p.jcPOVM.inner_measure hSm]
  let φ : JCOutcomeSpace → ℂ := fun ω ↦ ⟪ξ, p.jcPOVMDensity ω ξ⟫_ℂ
  let μ₁ := p.jcMeasure1.map inl₁
  let μ₂ := (p.jcMeasure2.map inl₂).map inr₁
  let μ₃ := ((Measure.dirac () : Measure Unit).map inr₂).map inr₁
  have hμ_eq : p.jcOutcomeMeasure = μ₁ + μ₂ + μ₃ := p.jcOutcomeMeasure_def
  have hφ_int : Integrable φ (μ₁ + μ₂ + μ₃) := hμ_eq ▸ p.jcPOVM.integrable_inner_self ξ
  have h12 : Integrable φ (μ₁ + μ₂) := (integrable_add_measure.mp hφ_int).1
  have h3 : Integrable φ μ₃ := (integrable_add_measure.mp hφ_int).2
  have h1 : Integrable φ μ₁ := (integrable_add_measure.mp h12).1
  have h2 : Integrable φ μ₂ := (integrable_add_measure.mp h12).2
  change ∫ ω in S, φ ω ∂p.jcOutcomeMeasure = ⟪ξ, p.subspace1.starProjection ξ⟫_ℂ
  have h12_on : Integrable φ (μ₁.restrict S + μ₂.restrict S) :=
    Integrable.add_measure h1.integrableOn h2.integrableOn
  rw [hμ_eq, Measure.restrict_add, Measure.restrict_add,
    integral_add_measure h12_on h3.integrableOn,
    integral_add_measure h1.integrableOn h2.integrableOn]
  have hμ2S : μ₂ S = 0 := by
    dsimp [μ₂]; rw [Measure.map_apply measurable_inr hSm]
    have hpre2 : inr₁ ⁻¹' S = ∅ := by ext x; simp [S, inl₁, inr₁]
    rw [hpre2, measure_empty]
  have hμ3S : μ₃ S = 0 := by
    dsimp [μ₃]; rw [Measure.map_apply measurable_inr hSm]
    have hpre3 : inr₁ ⁻¹' S = ∅ := by ext x; simp [S, inl₁, inr₁]
    rw [hpre3, measure_empty]
  rw [Measure.restrict_eq_zero.mpr hμ2S, Measure.restrict_eq_zero.mpr hμ3S,
    integral_zero_measure, add_zero, add_zero]
  dsimp [μ₁]
  rw [MeasurableEmbedding.inl.setIntegral_map]
  have hpre : inl₁ ⁻¹' S = Set.univ := by ext z; simp [S, inl₁]
  rw [hpre, Measure.restrict_univ]
  have hcomp : (fun z : ℝ × ℝ ↦ φ (inl₁ z)) =
      fun z : ℝ × ℝ ↦ ((‖⟪p.gkState1 z.1 z.2, ξ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    ext ⟨x, y⟩
    exact inner_rankOne_self_eq_norm_sq (p.gkState1 x y) ξ
  rw [hcomp]
  have hcast : (∫ z : ℝ × ℝ, ((‖⟪p.gkState1 z.1 z.2, ξ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) ∂p.jcMeasure1) =
      ((∫ z : ℝ × ℝ, ‖⟪p.gkState1 z.1 z.2, ξ⟫_ℂ‖ ^ 2 ∂p.jcMeasure1 : ℝ) : ℂ) :=
    integral_ofReal
  rw [hcast, (p.integrable_and_integral_norm_sq_gkState1 ξ).2, inner_starProjection_self]

/-- Total lower-branch projection `M₂(ℝ²) = P₂`. -/
theorem jcPOVM_measure_branch2_univ (p : JCParams) :
    p.jcBranchMeasure2 Set.univ = p.subspace2.starProjection := by
  have huniv := p.jcPOVM_measure_decomp MeasurableSet.univ
  have hpre1 : Sum.inl ⁻¹' (Set.univ : Set JCOutcomeSpace) = Set.univ := rfl
  have hpre2 : Sum.inl ⁻¹' (Sum.inr ⁻¹' (Set.univ : Set JCOutcomeSpace)) = Set.univ := rfl
  have hpre3 : Sum.inr ⁻¹' (Sum.inr ⁻¹' (Set.univ : Set JCOutcomeSpace)) = {()} := by
    ext ⟨⟩; simp
  rw [p.jcPOVM.measure_univ, hpre1, hpre2, hpre3, p.jcPOVM_measure_branch1_univ,
    p.jcPOVM_measure_branch3_singleton] at huniv
  have hsum := p.starProjection_add_subspaces
  change p.subspace1.starProjection + p.subspace2.starProjection + p.subspace3.starProjection = 1
    at hsum
  have heq : p.subspace1.starProjection + p.jcBranchMeasure2 Set.univ +
      p.subspace3.starProjection =
      p.subspace1.starProjection + p.subspace2.starProjection +
        p.subspace3.starProjection := by
    rw [← huniv, hsum]
  exact add_left_cancel (add_right_cancel heq)

/-- Unitary orbit covariance of `jcPOVMDensity`: conjugating the POVM density by
`U_t = exp(-i t H)` translates the phase variable `y ↦ y + t` on both Gazeau–Klauder `ℝ²` branches
and fixes `P₃`. -/
theorem unitaryEvolution_conj_jcPOVMDensity (p : JCParams) (t : ℝ) (ω : JCOutcomeSpace) :
    p.unitaryEvolution t ∘L p.jcPOVMDensity ω ∘L p.unitaryEvolution (-t) =
      p.jcPOVMDensity (jcTimeShift t ω) := by
  rcases ω with ⟨x, y⟩ | ⟨x, y⟩ | ⟨⟩
  · simp only [jcPOVMDensity_inl, jcTimeShift_inl]
    rw [InnerProductSpace.rankOne_comp, p.adjoint_unitaryEvolution (-t), neg_neg,
      InnerProductSpace.comp_rankOne, p.unitaryEvolution_gkState1]
  · simp only [jcPOVMDensity_inr_inl, jcTimeShift_inr_inl]
    rw [InnerProductSpace.rankOne_comp, p.adjoint_unitaryEvolution (-t), neg_neg,
      InnerProductSpace.comp_rankOne, p.unitaryEvolution_gkState2]
  · change p.unitaryEvolution t ∘L p.subspace3.starProjection ∘L p.unitaryEvolution (-t) =
      p.subspace3.starProjection
    ext ψ
    simp only [ContinuousLinearMap.comp_apply]
    have hcomm : ∀ φ : JCHilbertSpace,
        p.unitaryEvolution t (p.subspace3.starProjection φ) =
          p.subspace3.starProjection (p.unitaryEvolution t φ) := by
      intro φ
      have hdecomp : φ = (p.subspace1.starProjection φ + p.subspace2.starProjection φ) +
          p.subspace3.starProjection φ := by
        have h := DFunLike.congr_fun p.starProjection_add_subspaces φ
        simpa [add_assoc] using h.symm
      conv_rhs => rw [hdecomp]
      rw [map_add (p.unitaryEvolution t), map_add (p.unitaryEvolution t),
        map_add p.subspace3.starProjection, map_add p.subspace3.starProjection]
      have h1 : p.subspace3.starProjection
          (p.unitaryEvolution t (p.subspace1.starProjection φ)) = 0 :=
        p.starProjection_subspace3_of_mem_subspace1
          (p.unitaryEvolution_mem_subspace1 t (Submodule.starProjection_apply_mem _ φ))
      have h2 : p.subspace3.starProjection
          (p.unitaryEvolution t (p.subspace2.starProjection φ)) = 0 :=
        p.starProjection_subspace3_of_mem_subspace2
          (p.unitaryEvolution_mem_subspace2 t (Submodule.starProjection_apply_mem _ φ))
      have h3 : p.subspace3.starProjection
          (p.unitaryEvolution t (p.subspace3.starProjection φ)) =
            p.unitaryEvolution t (p.subspace3.starProjection φ) :=
        Submodule.starProjection_eq_self_iff.mpr
          (p.unitaryEvolution_mem_subspace3 t (Submodule.starProjection_apply_mem _ φ))
      rw [h1, h2, h3, add_zero, zero_add]
    rw [hcomm (p.unitaryEvolution (-t) ψ), ← ContinuousLinearMap.comp_apply (p.unitaryEvolution t),
      p.unitaryEvolution_comp_neg, ContinuousLinearMap.id_apply]

/-- Generalized Heisenberg quantum channel `Φ*` associated with `jcPOVM`. -/
def jcGeneralizedDualChannel (p : JCParams) :
    ((JCOutcomeSpace →₂[p.jcOutcomeMeasure] JCHilbertSpace) →L[ℂ]
      (JCOutcomeSpace →₂[p.jcOutcomeMeasure] JCHilbertSpace)) →L[ℂ]
      (JCHilbertSpace →L[ℂ] JCHilbertSpace) :=
  generalizedDualChannel p.jcPOVM

/-- Graph Heisenberg channel `Ψ̂* : L^∞(Ω, jcOutcomeMeasure) → B(H)` associated with `jcPOVM`. -/
def jcGraphChannelDual (p : JCParams) :
    Lp ℂ ∞ p.jcOutcomeMeasure →L[ℂ] (JCHilbertSpace →L[ℂ] JCHilbertSpace) :=
  graphChannelDual p.jcPOVM

/-- Unitality, completeSpace positivity, ultraweak continuity, and trace-class duality of
`jcGeneralizedDualChannel`. -/
theorem jcGeneralizedDualChannel_properties (p : JCParams) :
    p.jcGeneralizedDualChannel 1 = 1 ∧
    (∀ (k : ℕ)
       (M : CStarMatrix (Fin k) (Fin k)
         ((JCOutcomeSpace →₂[p.jcOutcomeMeasure] JCHilbertSpace) →L[ℂ]
           (JCOutcomeSpace →₂[p.jcOutcomeMeasure] JCHilbertSpace))),
       0 ≤ M → 0 ≤ M.map p.jcGeneralizedDualChannel) ∧
    Continuous (fun T :
        ContinuousLinearMapUltraweak ℂ
          (JCOutcomeSpace →₂[p.jcOutcomeMeasure] JCHilbertSpace)
          (JCOutcomeSpace →₂[p.jcOutcomeMeasure] JCHilbertSpace) ↦
        ContinuousLinearMapUltraweak.ofCLM (p.jcGeneralizedDualChannel T.toCLM)) ∧
    (∀ {ρ : JCHilbertSpace →L[ℂ] JCHilbertSpace},
       ρ ∈ TraceClassIdeal JCHilbertSpace →
       ∀ (x : JCHilbertSpace →L[ℂ] JCHilbertSpace) (f : Lp ℂ ∞ p.jcOutcomeMeasure),
         (ρ ∘L generalizedDualTensor p.jcPOVM x f).operatorTrace =
           ∫ ω, f ω *
             (CFC.sqrt (p.jcPOVM ω) ∘L ρ ∘L CFC.sqrt (p.jcPOVM ω) ∘L x).operatorTrace
               ∂p.jcOutcomeMeasure) :=
  ⟨(generalizedDualChannel_unital p.jcPOVM).1,
   (generalizedDualChannel_completelyPositive p.jcPOVM).1,
   generalizedDualChannel_normal p.jcPOVM,
   fun hρ x f ↦ generalizedChannel_trace_duality p.jcPOVM hρ x f⟩

/-- Generation of the norm-closed and ultraweakly closed non-commutative operator graphs of
`jcPOVM` by `jcGraphChannelDual`. -/
theorem jcComplementaryChannel_determines_operatorGraph (p : JCParams) :
    (LinearMap.range p.jcGraphChannelDual.toLinearMap).topologicalClosure =
      p.jcPOVM.normOperatorGraph ∧
    ultraweakClosureSubmodule (LinearMap.range p.jcGraphChannelDual.toLinearMap) =
      p.jcPOVM.ultraweakOperatorGraph := by
  have h := complementaryChannel_determines_operatorGraph p.jcPOVM
  exact ⟨h.2.1, h.2.2⟩

end POVMAndChannels

section QuantumAnticlique

/-- Pointwise compression of `jcPOVMDensity ω` to `subspace3` (`P₃`): vanishes on both continuous
Gazeau–Klauder `ℝ²` branches (`H₁ ⊥ H₃`, `H₂ ⊥ H₃`) and equals `P₃` at the atom `.inr (.inr ())`. -/
theorem starProjection_subspace3_comp_jcPOVMDensity (p : JCParams) (ω : JCOutcomeSpace) :
    p.subspace3.starProjection ∘L p.jcPOVMDensity ω ∘L p.subspace3.starProjection =
      (if ω = .inr (.inr ()) then (1 : ℂ) else 0) • p.subspace3.starProjection := by
  have hadj_P3 : ContinuousLinearMap.adjoint p.subspace3.starProjection =
      p.subspace3.starProjection :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mp
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
        (Submodule.starProjection_isSymmetric p.subspace3))
  rcases ω with ⟨x, y⟩ | ⟨x, y⟩ | ⟨⟩
  · simp only [jcPOVMDensity_inl, reduceCtorEq, ↓reduceIte, zero_smul]
    rw [InnerProductSpace.rankOne_comp, hadj_P3, InnerProductSpace.comp_rankOne,
      p.starProjection_subspace3_of_mem_subspace1 (p.gkState1_mem_subspace1 x y), map_zero]
  · simp only [jcPOVMDensity_inr_inl, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, zero_smul]
    rw [InnerProductSpace.rankOne_comp, hadj_P3, InnerProductSpace.comp_rankOne,
      p.starProjection_subspace3_of_mem_subspace2 (p.gkState2_mem_subspace2 x y), map_zero]
  · change p.subspace3.starProjection ∘L p.subspace3.starProjection ∘L
        p.subspace3.starProjection =
      (if (Sum.inr (Sum.inr ()) : JCOutcomeSpace) = .inr (.inr ()) then (1 : ℂ) else 0) •
        p.subspace3.starProjection
    simp only [↓reduceIte, one_smul]
    ext ψ
    simp only [ContinuousLinearMap.comp_apply]
    have h1 : p.subspace3.starProjection (p.subspace3.starProjection ψ) =
        p.subspace3.starProjection ψ :=
      Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ ψ)
    rw [h1, h1]

/-- Compression of every POVM effect `M(B)` (`B ⊆ Ω` measurable) onto `subspace3`:
`P₃ M(B) P₃ ∈ ℂ • P₃` (with scalar `1` if `pt ∈ B`, else `0`). -/
theorem exists_scalar_starProjection_subspace3_comp_jcPOVM_measure (p : JCParams)
    (B : Set JCOutcomeSpace) (hB : MeasurableSet B) :
    ∃ c : ℂ,
      p.subspace3.starProjection ∘L p.jcPOVM.measure B ∘L p.subspace3.starProjection =
        c • p.subspace3.starProjection := by
  classical
  refine ⟨if (.inr (.inr ()) : JCOutcomeSpace) ∈ B then 1 else 0, ?_⟩
  ext η
  refine ext_inner_left ℂ fun ξ ↦ ?_
  have hsym_P3 : ∀ u v : JCHilbertSpace,
      ⟪u, p.subspace3.starProjection v⟫_ℂ = ⟪p.subspace3.starProjection u, v⟫_ℂ :=
    fun u v ↦ (Submodule.starProjection_isSymmetric p.subspace3 u v).symm
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hsym_P3,
    p.jcPOVM.inner_measure hB]
  have hint : ∀ ω : JCOutcomeSpace,
      ⟪p.subspace3.starProjection ξ, p.jcPOVMDensity ω (p.subspace3.starProjection η)⟫_ℂ =
        (if ω = .inr (.inr ()) then (1 : ℂ) else 0) *
          ⟪ξ, p.subspace3.starProjection η⟫_ℂ := by
    intro ω
    rw [← hsym_P3 ξ (p.jcPOVMDensity ω (p.subspace3.starProjection η))]
    change ⟪ξ, (p.subspace3.starProjection ∘L p.jcPOVMDensity ω ∘L
      p.subspace3.starProjection) η⟫_ℂ = _
    rw [p.starProjection_subspace3_comp_jcPOVMDensity ω, smul_apply, inner_smul_right]
  change (∫ ω in B, ⟪p.subspace3.starProjection ξ, p.jcPOVMDensity ω
      (p.subspace3.starProjection η)⟫_ℂ ∂p.jcOutcomeMeasure) = _
  simp_rw [hint]
  by_cases hmem : (.inr (.inr ()) : JCOutcomeSpace) ∈ B
  · simp only [hmem, ↓reduceIte, one_smul]
    have heq_on : Set.EqOn
        (fun ω : JCOutcomeSpace ↦
          (if ω = .inr (.inr ()) then (1 : ℂ) else 0) * ⟪ξ, p.subspace3.starProjection η⟫_ℂ)
        (Set.indicator {.inr (.inr ())} (fun _ ↦ ⟪ξ, p.subspace3.starProjection η⟫_ℂ)) B := by
      intro ω _
      by_cases hω : ω = .inr (.inr ()) <;> simp [hω]
    have hS : B ∩ ({.inr (.inr ())} : Set JCOutcomeSpace) = {.inr (.inr ())} :=
      Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hmem)
    let inr₂ : Unit → (ℝ × ℝ) ⊕ Unit := Sum.inr
    let inr₁ : (ℝ × ℝ) ⊕ Unit → JCOutcomeSpace := Sum.inr
    have hSm : MeasurableSet ({.inr (.inr ())} : Set JCOutcomeSpace) := by
      have heq : ({.inr (.inr ())} : Set JCOutcomeSpace) =
          inr₁ '' (inr₂ '' ({()} : Set Unit)) := by ext ω; simp [inr₁, inr₂]
      rw [heq]
      exact MeasurableEmbedding.inr.measurableSet_image.mpr
        (MeasurableEmbedding.inr.measurableSet_image.mpr (MeasurableSet.singleton ()))
    rw [setIntegral_congr_fun hB heq_on, setIntegral_indicator hSm, hS]
    have hmeas_one : p.jcOutcomeMeasure {.inr (.inr ())} = 1 := by
      rw [p.jcOutcomeMeasure_def]
      simp only [add_apply, Measure.map_apply measurable_inl hSm,
        Measure.map_apply measurable_inr hSm,
        Measure.map_apply measurable_inl (measurable_inr hSm),
        Measure.map_apply measurable_inr (measurable_inr hSm)]
      have hpre1 : Sum.inl ⁻¹' ({.inr (.inr ())} : Set JCOutcomeSpace) = ∅ := by ext x; simp
      have hpre2 : Sum.inl ⁻¹' (Sum.inr ⁻¹' ({.inr (.inr ())} : Set JCOutcomeSpace)) = ∅ := by
        ext x; simp
      have hpre3 : Sum.inr ⁻¹' (Sum.inr ⁻¹' ({.inr (.inr ())} : Set JCOutcomeSpace)) = {()} := by
        ext ⟨⟩; simp
      simp [hpre1, hpre2, hpre3]
    rw [setIntegral_const, Measure.real, hmeas_one, ENNReal.toReal_one, one_smul]
  · simp only [hmem, ↓reduceIte, zero_smul, zero_apply, inner_zero_right]
    have hzero_on : Set.EqOn
        (fun ω : JCOutcomeSpace ↦
          (if ω = .inr (.inr ()) then (1 : ℂ) else 0) * ⟪ξ, p.subspace3.starProjection η⟫_ℂ)
        (fun _ ↦ 0) B := by
      intro ω hωB
      have hne : ω ≠ .inr (.inr ()) := fun h ↦ hmem (h ▸ hωB)
      simp [hne]
    rw [setIntegral_congr_fun hB hzero_on, integral_zero]

/-- `subspace3` (`H₃`, with `dim H₃ = K₀ ≥ 3`) is an explicit Knill–Laflamme quantum anticlique for
the ultraweak non-commutative operator graph generated by `jcPOVM`. -/
theorem isQuantumAnticlique_jcPOVM_ultraweakOperatorGraph (p : JCParams) :
    IsQuantumAnticlique p.jcPOVM.ultraweakOperatorGraph p.subspace3 :=
  (p.jcPOVM.isQuantumAnticlique_ultraweakOperatorGraph_iff p.subspace3_ne_bot).mpr
    p.exists_scalar_starProjection_subspace3_comp_jcPOVM_measure

/-- `subspace3` (`H₃`, with `dim H₃ = K₀ ≥ 3`) is an explicit Knill–Laflamme quantum anticlique for
the norm-closed non-commutative operator graph generated by `jcPOVM`. -/
theorem isQuantumAnticlique_jcPOVM_normOperatorGraph (p : JCParams) :
    IsQuantumAnticlique p.jcPOVM.normOperatorGraph p.subspace3 :=
  (p.jcPOVM.isQuantumAnticlique_normOperatorGraph_iff p.subspace3_ne_bot).mpr
    p.exists_scalar_starProjection_subspace3_comp_jcPOVM_measure

/-- `subspace3` (`H₃`) is a Knill–Laflamme quantum anticlique for `jcPOVM.measureSpan`. -/
theorem isQuantumAnticlique_jcPOVM_measureSpan (p : JCParams) :
    IsQuantumAnticlique p.jcPOVM.measureSpan p.subspace3 :=
  IsQuantumAnticlique.mono (le_ultraweakClosureSubmodule _)
    p.jcPOVM.isOperatorSystem_measureSpan.one_mem
    p.isQuantumAnticlique_jcPOVM_ultraweakOperatorGraph

/-- `subspace3` (`H₃`, with `dim H₃ = K₀ ≥ 3`) is an explicit Knill–Laflamme quantum anticlique for
the range of the constructed graph channel `jcGraphChannelDual`. -/
theorem isQuantumAnticlique_jcGraphChannelDual (p : JCParams) :
    IsQuantumAnticlique (LinearMap.range p.jcGraphChannelDual.toLinearMap) p.subspace3 :=
  (complementaryChannel_quantumAnticlique_iff p.jcPOVM).mp
    p.isQuantumAnticlique_jcPOVM_ultraweakOperatorGraph

/-- Non-degeneracy of the Jaynes–Cummings operator graph: the full Hilbert space `⊤` is **not** a
quantum anticlique for `jcPOVM.ultraweakOperatorGraph` (the graph strictly exceeds `ℂ • I`). -/
theorem not_isQuantumAnticlique_jcPOVM_top (p : JCParams) :
    ¬ IsQuantumAnticlique p.jcPOVM.ultraweakOperatorGraph ⊤ := by
  have htop_ne : (⊤ : Submodule ℂ JCHilbertSpace) ≠ ⊥ := by
    intro h
    have h0 : stateGround 0 ∈ (⊤ : Submodule ℂ JCHilbertSpace) := Submodule.mem_top
    rw [h, Submodule.mem_bot] at h0
    have hn : ‖stateGround 0‖ = 1 := norm_stateGround_zero
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  rw [isQuantumAnticlique_iff_exists_scalar p.jcPOVM.one_mem_ultraweakOperatorGraph htop_ne]
  intro hforall
  let inr₂ : Unit → (ℝ × ℝ) ⊕ Unit := Sum.inr
  let inr₁ : (ℝ × ℝ) ⊕ Unit → JCOutcomeSpace := Sum.inr
  let S : Set JCOutcomeSpace := {.inr (.inr ())}
  have hS_eq : S = inr₁ '' (inr₂ '' ({()} : Set Unit)) := by ext ω; simp [S, inr₁, inr₂]
  have hSm : MeasurableSet S := by
    rw [hS_eq]
    exact MeasurableEmbedding.inr.measurableSet_image.mpr
      (MeasurableEmbedding.inr.measurableSet_image.mpr (MeasurableSet.singleton ()))
  have hPS_mem : p.jcPOVM.measure S ∈ p.jcPOVM.ultraweakOperatorGraph :=
    p.jcPOVM.measure_mem_ultraweakOperatorGraph hSm
  have hPS_eq : p.jcPOVM.measure S = p.subspace3.starProjection := by
    rw [hS_eq]
    exact p.jcPOVM_measure_branch3_singleton
  obtain ⟨c, hc⟩ := hforall (p.jcPOVM.measure S) hPS_mem
  have htop_proj : ∀ v : JCHilbertSpace, (⊤ : Submodule ℂ JCHilbertSpace).starProjection v = v :=
    fun v ↦ Submodule.starProjection_eq_self_iff.mpr Submodule.mem_top
  have heval_g := DFunLike.congr_fun hc (stateGround 0)
  simp only [ContinuousLinearMap.comp_apply, smul_apply, htop_proj, hPS_eq,
    Submodule.starProjection_eq_self_iff.mpr p.stateGround_zero_mem_subspace3] at heval_g
  have hc1 : c = 1 := by
    have hinner := congrArg (fun v ↦ ⟪stateGround 0, v⟫_ℂ) heval_g
    simp only [inner_smul_right, inner_stateGround_stateGround, ↓reduceIte, mul_one] at hinner
    exact hinner.symm
  have heval_plus := DFunLike.congr_fun hc (p.dressedPlus 1)
  rw [hc1, one_smul] at heval_plus
  simp only [ContinuousLinearMap.comp_apply, htop_proj, hPS_eq,
    p.starProjection_subspace3_of_mem_subspace1 (p.dressedPlus_mem_subspace1 0)] at heval_plus
  have hn : ‖p.dressedPlus 1‖ = 1 := p.norm_dressedPlus_succ 0
  rw [← heval_plus, norm_zero] at hn
  exact zero_ne_one hn

end QuantumAnticlique

end JCParams

/-- Concrete non-resonant, strictly coupled Jaynes–Cummings parameter instance
(`ω_f = 2`, `ω_s = 1`, `κ = 1`, with `Δ = 1 > 0` and `κ > 0`). -/
def exampleJCParams : JCParams where
  ωf := 2
  ωs := 1
  κ := 1
  hωf := by norm_num
  hωs := by norm_num
  hκ := by norm_num

/-- Joint intended-domain non-vacuity witness: on `exampleJCParams`, the coupling and detuning are
strictly nonzero, `3 ≤ dim H₃ = K₀`, the Gazeau–Klauder POVM and generalized channel are unital,
`H₃` is a Knill–Laflamme quantum anticlique for both the ultraweak operator graph and the graph
channel range, and the full Hilbert space `⊤` is not a quantum anticlique. -/
theorem exampleJCParams_joint_nonvacuity :
    0 < exampleJCParams.κ ∧
    exampleJCParams.detuning ≠ 0 ∧
    3 ≤ Module.finrank ℂ exampleJCParams.subspace3 ∧
    exampleJCParams.jcPOVM.measure Set.univ = 1 ∧
    exampleJCParams.jcGeneralizedDualChannel 1 = 1 ∧
    IsQuantumAnticlique exampleJCParams.jcPOVM.ultraweakOperatorGraph
      exampleJCParams.subspace3 ∧
    IsQuantumAnticlique (LinearMap.range exampleJCParams.jcGraphChannelDual.toLinearMap)
      exampleJCParams.subspace3 ∧
    ¬ IsQuantumAnticlique exampleJCParams.jcPOVM.ultraweakOperatorGraph ⊤ := by
  refine ⟨by norm_num [exampleJCParams], by norm_num [exampleJCParams, JCParams.detuning_def],
    ?_, exampleJCParams.jcPOVM.measure_univ,
    exampleJCParams.jcGeneralizedDualChannel_properties.1,
    exampleJCParams.isQuantumAnticlique_jcPOVM_ultraweakOperatorGraph,
    exampleJCParams.isQuantumAnticlique_jcGraphChannelDual,
    exampleJCParams.not_isQuantumAnticlique_jcPOVM_top⟩
  rw [exampleJCParams.finrank_subspace3]
  exact exampleJCParams.three_le_thresholdK0

end Papers.arxiv_2403_06733

end
