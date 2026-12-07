module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dev Chheda, Ram Goel, Eddie Qiao, "Number
   of Independent Sets in Regular and Irregular Graphs: A 31 Year Journey", arXiv:2405.18815
   (v2), https://arxiv.org/abs/2405.18815. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18815.BoundFunctionals
public import PaperLib.InformationTheory.Entropy.Polymatroid
public import PaperLib.InformationTheory.ChannelCoding.BinarySymmetric
public import PaperLib.Combinatorics.SimpleGraph.RegularIndependentSet.KahnZhao
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.InformationTheory.Entropy.Conditional
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Kahn's Entropy Proof for Regular Bipartite Graphs

Formalization of Sections 2.2 and 2.3 of `arXiv:2405.18815v2`, establishing base-2 Shannon
entropy, conditional entropy, Shearer's lemma in bits, the binary-entropy calculus bound, the
two entropy chains on a uniformly chosen independent set of a $d$-regular bipartite graph, and
Kahn's theorem $i(G) \le (2^{d+1} - 1)^{|V|/(2d)}$ with equality on disjoint unions of $K_{d,d}$.

## Main declarations

- **Base-2 entropy & Shearer's lemma**: `shannonEntropy2`, `shannonEntropyRV2`,
  `condEntropyRV2`, `subsetEntropy2`, `shannonEntropy2_le_log2_card`,
  `condEntropyRV2_le_shannonEntropyRV2`, `condEntropyRV2_le_comp_right`,
  `shannonEntropyRV2_prod_eq_right`, `shannonEntropyRV2_pi_fin`, `shannonEntropyRV2_le_sum_fin`,
  `shearer_lemma_bits`.
- **Binary-entropy calculus**: `binEntropy2_add_mul_log2_le`.
- **Uniform independent-set model & chains**: `indepUniformPMF`, `indepUniformMeasure`,
  `shannonEntropyRV2_id_indepUniformMeasure`, `indV`, `partInd`, `noNeighborInd`,
  `noNeighborProb`, `condEntropyRV2_indV_noNeighborInd`, `kahn_entropy_chain_one`,
  `kahn_entropy_chain_two`.
- **Kahn's theorem**: `kahn_bipartite_regular_le`, `kahn_bipartite_regular_pow_le`,
  `kahn_bipartite_regular_eq_of_isDisjointUnionOfKdd`.

## Source correspondence

- `main.tex:129-210`: `lemma: Shearer`, Section 2.2 entropy inequalities, Section 2.3 uniform
  independent-set entropy chains, calculus optimization, and `thm:Kahn`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2405_18815

open SimpleGraph PaperLib.SimpleGraph

/-! ### 1. Base-2 Shannon Entropy, Conditional Entropy, and Shearer's Lemma -/

section BaseTwoEntropy

private lemma log_two_pos : 0 < Real.log 2 :=
  Real.log_pos one_lt_two

private lemma pmfShannonEntropyReal_le_log_of_support_subset {X : Type*} [Fintype X]
    (p : PMF X) (s : Finset X) (hsub : p.support ⊆ (s : Set X)) :
    InformationTheory.pmfShannonEntropyReal p ≤ Real.log (s.card : ℝ) := by
  obtain ⟨x₀, hx₀⟩ := p.support_nonempty
  have _ : Nonempty {x : X // x ∈ s} := ⟨⟨x₀, hsub hx₀⟩⟩
  let q : PMF {x : X // x ∈ s} := PMF.ofFintype (fun z ↦ p z.1) (by
    rw [← p.tsum_coe, tsum_fintype, Finset.sum_coe_sort s p]
    exact Finset.sum_subset (Finset.subset_univ s) fun x _ hxs ↦
      (p.apply_eq_zero_iff x).2 fun hxp ↦ hxs (hsub hxp))
  have hent_eq : InformationTheory.pmfShannonEntropyReal p =
      InformationTheory.pmfShannonEntropyReal q := by
    rw [InformationTheory.pmfShannonEntropyReal_def, InformationTheory.pmfShannonEntropyReal_def,
      show (∑ z : {x : X // x ∈ s}, Real.negMulLog (q z).toReal) =
        ∑ x ∈ s, Real.negMulLog (p x).toReal from
        Finset.sum_coe_sort s fun x ↦ Real.negMulLog (p x).toReal]
    exact (Finset.sum_subset (Finset.subset_univ s) fun x _ hxs ↦ by
      simp [(p.apply_eq_zero_iff x).2 fun hxp ↦ hxs (hsub hxp)]).symm
  rw [hent_eq]
  simpa [Fintype.card_coe] using InformationTheory.pmfShannonEntropyReal_le_log_card q

/-- Base-2 Shannon entropy in bits $H_2(\mu) = H_{\mathbb{R}}(\mu) / \ln 2$. -/
noncomputable def shannonEntropy2 {X : Type*} [Fintype X] [MeasurableSpace X]
    (μ : Measure X) : ℝ :=
  InformationTheory.shannonEntropyReal μ / Real.log 2

/-- Definitional unfolding of `shannonEntropy2`. -/
lemma shannonEntropy2_def {X : Type*} [Fintype X] [MeasurableSpace X] (μ : Measure X) :
    shannonEntropy2 μ = InformationTheory.shannonEntropyReal μ / Real.log 2 := by
  rfl

/-- Base-2 Shannon entropy of a probability measure on a finite space is nonnegative. -/
lemma shannonEntropy2_nonneg {X : Type*} [Fintype X] [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] :
    0 ≤ shannonEntropy2 μ :=
  div_nonneg (InformationTheory.shannonEntropyReal_nonneg μ) log_two_pos.le

/-- Upper bound `shannonEntropy2 μ ≤ log_2 |X|` for any finite probability measure `μ`. -/
lemma shannonEntropy2_le_log2_card {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) [IsProbabilityMeasure μ] :
    shannonEntropy2 μ ≤ Real.logb 2 (Fintype.card X) := by
  rw [shannonEntropy2_def, Real.logb]
  exact div_le_div_of_nonneg_right (InformationTheory.shannonEntropyReal_le_log_card μ)
    log_two_pos.le

/-- Base-2 Shannon entropy of the uniform distribution on a finite nonempty type `X`. -/
lemma shannonEntropy2_uniformFintype (X : Type*) [Fintype X] [Nonempty X] [MeasurableSpace X]
    [MeasurableSingletonClass X] :
    shannonEntropy2 (PMF.uniformFintype X).toMeasure = Real.logb 2 (Fintype.card X) := by
  rw [shannonEntropy2_def, InformationTheory.shannonEntropyReal_toMeasure,
    (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl, Real.logb]

/-- Base-2 Shannon entropy in bits $H_2(U) = H_{P,\mathbb{R}}(U) / \ln 2$ of a finite-valued
random variable `U : Ω → X`. -/
noncomputable def shannonEntropyRV2 {Ω X : Type*} [MeasurableSpace Ω] [Fintype X]
    [MeasurableSpace X] (U : Ω → X) (P : Measure Ω) : ℝ :=
  InformationTheory.shannonEntropyRVReal U P / Real.log 2

/-- Definitional unfolding of `shannonEntropyRV2`. -/
lemma shannonEntropyRV2_def {Ω X : Type*} [MeasurableSpace Ω] [Fintype X] [MeasurableSpace X]
    (U : Ω → X) (P : Measure Ω) :
    shannonEntropyRV2 U P = InformationTheory.shannonEntropyRVReal U P / Real.log 2 := by
  rfl

/-- Base-2 Shannon entropy of `id` equals `shannonEntropy2 P`. -/
lemma shannonEntropyRV2_id_eq {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] (P : Measure Ω) :
    shannonEntropyRV2 id P = shannonEntropy2 P := by
  rw [shannonEntropyRV2_def, InformationTheory.shannonEntropyRVReal_def, Measure.map_id,
    shannonEntropy2_def]

/-- Base-2 random-variable Shannon entropy is nonnegative under a probability measure. -/
lemma shannonEntropyRV2_nonneg {Ω X : Type*} [MeasurableSpace Ω] [Fintype X]
    [MeasurableSpace X] (U : Ω → X) (P : Measure Ω) [IsProbabilityMeasure P] :
    0 ≤ shannonEntropyRV2 U P := by
  rw [shannonEntropyRV2_def, InformationTheory.shannonEntropyRVReal_def]
  exact div_nonneg (InformationTheory.shannonEntropyReal_nonneg _) log_two_pos.le

/-- Invariance of `shannonEntropyRV2` under measurable equivalences. -/
lemma shannonEntropyRV2_comp_equiv {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass β] (e : α ≃ᵐ β)
    {U : Ω → α} {P : Measure Ω} (hU : AEMeasurable U P) :
    shannonEntropyRV2 (e ∘ U) P = shannonEntropyRV2 U P := by
  rw [shannonEntropyRV2_def, shannonEntropyRV2_def,
    InformationTheory.shannonEntropyRVReal_comp_equiv e hU]

/-- Post-processing contraction for base-2 Shannon entropy: `H_2(f ∘ U) ≤ H_2(U)`. -/
lemma shannonEntropyRV2_comp_le {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → X}
    (hU : AEMeasurable U P) {f : X → Y} (hf : Measurable f) :
    shannonEntropyRV2 (f ∘ U) P ≤ shannonEntropyRV2 U P := by
  rw [shannonEntropyRV2_def, shannonEntropyRV2_def]
  exact div_le_div_of_nonneg_right (InformationTheory.shannonEntropyRVReal_comp_le hU hf)
    log_two_pos.le

/-- Invariance of `shannonEntropyRV2` under injective post-composition. -/
lemma shannonEntropyRV2_comp_of_injective {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X]
    [Fintype Y] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → X}
    (hU : AEMeasurable U P) {f : X → Y} (hf : Function.Injective f) (hf_meas : Measurable f) :
    shannonEntropyRV2 (f ∘ U) P = shannonEntropyRV2 U P := by
  rw [shannonEntropyRV2_def, shannonEntropyRV2_def, InformationTheory.shannonEntropyRVReal_def,
    InformationTheory.shannonEntropyRVReal_def,
    ← AEMeasurable.map_map_of_aemeasurable hf_meas.aemeasurable hU]
  have h1 : ((P.map U).map f) = ((P.map U).toPMF.map f).toMeasure := by
    conv_lhs => rw [← (P.map U).toPMF_toMeasure]
    exact PMF.toMeasure_map f (P.map U).toPMF hf_meas
  rw [h1, InformationTheory.shannonEntropyReal_toMeasure,
    InformationTheory.pmfShannonEntropyReal_map_of_injective _ hf]
  conv_rhs => rw [← (P.map U).toPMF_toMeasure, InformationTheory.shannonEntropyReal_toMeasure]

/-- Base-2 conditional Shannon entropy in bits:
$H_2(U \mid V) = H_{P,\mathbb{R}}(U \mid V) / \ln 2$. -/
noncomputable def condEntropyRV2 {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω) : ℝ :=
  InformationTheory.condEntropyRVReal U V P / Real.log 2

/-- Conditional base-2 entropy is nonnegative under a probability measure. -/
lemma condEntropyRV2_nonneg {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    0 ≤ condEntropyRV2 U V P := by
  rw [condEntropyRV2]
  exact div_nonneg (InformationTheory.condEntropyRVReal_nonneg U V P) log_two_pos.le

/-- Conditioning reduces base-2 entropy: `H_2(U ∣ V) ≤ H_2(U)`. -/
lemma condEntropyRV2_le_shannonEntropyRV2 {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X]
    [Fintype Y] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condEntropyRV2 U V P ≤ shannonEntropyRV2 U P := by
  rw [condEntropyRV2, shannonEntropyRV2_def]
  exact div_le_div_of_nonneg_right
    (InformationTheory.condEntropyRVReal_le_shannonEntropyRVReal hU hV) log_two_pos.le

/-- Conditional data-processing inequality in bits: `H_2(U ∣ V) ≤ H_2(U ∣ h ∘ V)`. -/
lemma condEntropyRV2_le_comp_right {Ω X Y Z : Type*} [MeasurableSpace Ω] [Fintype X]
    [Fintype Y] [Fintype Z] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y] [MeasurableSingletonClass Z]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) {h : Y → Z} (hh : Measurable h) :
    condEntropyRV2 U V P ≤ condEntropyRV2 U (h ∘ V) P := by
  rw [condEntropyRV2, condEntropyRV2]
  exact div_le_div_of_nonneg_right
    (InformationTheory.condEntropyRVReal_le_comp_right hU hV hh) log_two_pos.le

/-- Binary chain rule in bits: `H_2(U, V) = H_2(V) + H_2(U ∣ V)`. -/
lemma shannonEntropyRV2_prod_eq_right {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X]
    [Fintype Y] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsFiniteMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    shannonEntropyRV2 (fun ω ↦ (U ω, V ω)) P =
      shannonEntropyRV2 V P + condEntropyRV2 U V P := by
  rw [shannonEntropyRV2_def, shannonEntropyRV2_def, condEntropyRV2,
    InformationTheory.shannonEntropyRVReal_prod_eq_right hU hV, add_div]

/-- Difference identity for base-2 conditional entropy: `H_2(U ∣ V) = H_2(U, V) - H_2(V)`. -/
lemma condEntropyRV2_eq_sub {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsFiniteMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condEntropyRV2 U V P =
      shannonEntropyRV2 (fun ω ↦ (U ω, V ω)) P - shannonEntropyRV2 V P := by
  linarith [shannonEntropyRV2_prod_eq_right hU hV]

/-- Explicit double-sum formula for base-2 conditional entropy in bits. -/
lemma condEntropyRV2_eq_sum {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    let ρ := P.map fun ω ↦ (U ω, V ω)
    condEntropyRV2 U V P =
      ∑ y : Y, ∑ x : X, ρ.real {(x, y)} * Real.logb 2 (ρ.snd.real {y} / ρ.real {(x, y)}) := by
  intro ρ
  rw [condEntropyRV2, InformationTheory.condEntropyRVReal_def,
    InformationTheory.condEntropyReal_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [Real.logb, mul_div_assoc]

/-- Conditional chain rule in bits: `H_2((U, V) ∣ W) = H_2(V ∣ W) + H_2(U ∣ (V, W))`. -/
lemma condEntropyRV2_prod_left {Ω X Y Z : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [Fintype Z] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y] [MeasurableSingletonClass Z]
    {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω} [IsFiniteMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condEntropyRV2 (fun ω ↦ (U ω, V ω)) W P =
      condEntropyRV2 V W P + condEntropyRV2 U (fun ω ↦ (V ω, W ω)) P := by
  rw [condEntropyRV2, condEntropyRV2, condEntropyRV2,
    InformationTheory.condEntropyRVReal_prod_left hU hV hW, add_div]

/-- Invariance of `condEntropyRV2` under measurable equivalences on the left variable. -/
lemma condEntropyRV2_comp_equiv_left {Ω X X' Y : Type*} [MeasurableSpace Ω] [Fintype X]
    [Fintype X'] [Fintype Y] [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSpace Y]
    [MeasurableSingletonClass X'] [MeasurableSingletonClass Y] (e : X ≃ᵐ X')
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condEntropyRV2 (e ∘ U) V P = condEntropyRV2 U V P := by
  rw [condEntropyRV2, condEntropyRV2,
    InformationTheory.condEntropyRVReal_comp_equiv_left e hU hV]

/-- Invariance of `condEntropyRV2` under injective post-composition on the left variable. -/
lemma condEntropyRV2_comp_of_injective_left {Ω X X' Y : Type*} [MeasurableSpace Ω] [Fintype X]
    [Fintype X'] [Fintype Y] [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass X'] [MeasurableSingletonClass Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → X} {V : Ω → Y} (hU : AEMeasurable U P)
    (hV : AEMeasurable V P) {f : X → X'} (hf : Function.Injective f) (hf_meas : Measurable f) :
    condEntropyRV2 (f ∘ U) V P = condEntropyRV2 U V P := by
  rw [condEntropyRV2_eq_sub (hf_meas.comp_aemeasurable hU) hV, condEntropyRV2_eq_sub hU hV]
  have hmap : (fun ω ↦ ((f ∘ U) ω, V ω)) = (Prod.map f id) ∘ fun ω ↦ (U ω, V ω) := rfl
  rw [hmap, shannonEntropyRV2_comp_of_injective (hU.prodMk hV)
    (hf.prodMap Function.injective_id) (hf_meas.prodMap measurable_id)]

/-- Additive $n$-variable chain rule in bits for discrete Shannon entropy. -/
lemma shannonEntropyRV2_pi_fin {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {α : Fin n → Type*}
    [∀ k, Fintype (α k)] [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSingletonClass (α k)]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ∀ k : Fin n, Ω → α k}
    (hU : ∀ k, AEMeasurable (U k) P) :
    shannonEntropyRV2 (fun ω (k : Fin n) ↦ U k ω) P = ∑ k : Fin n,
      condEntropyRV2 (U k) (fun ω (j : Fin k.val) ↦ U ⟨j.val, j.isLt.trans k.isLt⟩ ω) P := by
  rw [shannonEntropyRV2_def, InformationTheory.shannonEntropyRVReal_pi_fin hU, Finset.sum_div]
  rfl

/-- Subadditivity of joint Shannon entropy in bits: $H_2(U_1, \dots, U_n) \le \sum_k H_2(U_k)$. -/
lemma shannonEntropyRV2_le_sum_fin {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {α : Fin n → Type*}
    [∀ k, Fintype (α k)] [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSingletonClass (α k)]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ∀ k : Fin n, Ω → α k}
    (hU : ∀ k, AEMeasurable (U k) P) :
    shannonEntropyRV2 (fun ω (k : Fin n) ↦ U k ω) P ≤ ∑ k : Fin n, shannonEntropyRV2 (U k) P := by
  rw [shannonEntropyRV2_pi_fin hU]
  exact Finset.sum_le_sum fun k _ ↦
    condEntropyRV2_le_shannonEntropyRV2 (hU k) (AEMeasurable.of_eval fun j ↦ hU _)

/-- Conditional subadditivity in bits:
$H_2((U_k)_{k \in \mathrm{Fin}\,n} \mid W) \le \sum_k H_2(U_k \mid W)$. -/
lemma condEntropyRV2_pi_fin_le_sum {Ω Y : Type*} [MeasurableSpace Ω] [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {n : ℕ} {α : Fin n → Type*}
    [∀ k, Fintype (α k)] [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSingletonClass (α k)]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ∀ k : Fin n, Ω → α k}
    {W : Ω → Y} (hU : ∀ k, AEMeasurable (U k) P) (hW : AEMeasurable W P) :
    condEntropyRV2 (fun ω (k : Fin n) ↦ U k ω) W P ≤
      ∑ k : Fin n, condEntropyRV2 (U k) W P := by
  induction n with
  | zero =>
    have _ : Unique (∀ k : Fin 0, α k) := inferInstance
    rw [Finset.univ_eq_empty, Finset.sum_empty, condEntropyRV2,
      show (fun ω (k : Fin 0) ↦ U k ω) = fun _ ↦ default from
        funext fun _ ↦ Subsingleton.elim _ _,
      InformationTheory.condEntropyRVReal_const_left default hW, zero_div]
  | succ m ih =>
    let e : (∀ k : Fin (m + 1), α k) ≃ᵐ α (Fin.last m) × (∀ j : Fin m, α j.castSucc) :=
      ⟨(Fin.snocEquiv α).symm, Measurable.of_discrete, Measurable.of_discrete⟩
    have hcomp : condEntropyRV2 (fun ω (k : Fin (m + 1)) ↦ U k ω) W P =
        condEntropyRV2 (fun ω ↦ (U (Fin.last m) ω, fun j : Fin m ↦ U j.castSucc ω)) W P := by
      rw [show (fun ω ↦ (U (Fin.last m) ω, fun j : Fin m ↦ U j.castSucc ω)) =
          e ∘ fun ω (k : Fin (m + 1)) ↦ U k ω by funext ω; ext1 <;> [rfl; (funext j; rfl)]]
      exact (condEntropyRV2_comp_equiv_left e (AEMeasurable.of_eval hU) hW).symm
    rw [hcomp, condEntropyRV2_prod_left (hU (Fin.last m))
      (AEMeasurable.of_eval fun j : Fin m ↦ hU j.castSucc) hW, Fin.sum_univ_castSucc]
    have hlast : condEntropyRV2 (U (Fin.last m))
        (fun ω ↦ (fun j : Fin m ↦ U j.castSucc ω, W ω)) P ≤
        condEntropyRV2 (U (Fin.last m)) W P := by
      change condEntropyRV2 (U (Fin.last m)) _ P ≤
        condEntropyRV2 (U (Fin.last m))
          (Prod.snd ∘ fun ω ↦ (fun j : Fin m ↦ U j.castSucc ω, W ω)) P
      exact condEntropyRV2_le_comp_right (hU (Fin.last m))
        ((AEMeasurable.of_eval fun j : Fin m ↦ hU j.castSucc).prodMk hW) measurable_snd
    linarith [ih fun j ↦ hU j.castSucc]

/-- Finset-indexed conditional subadditivity in bits:
$H_2((U_i)_{i \in s} \mid W) \le \sum_{i \in s} H_2(U_i \mid W)$. -/
lemma condEntropyRV2_pi_finset_le_sum {Ω ι Y : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] (s : Finset ι) {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ∀ i : ι, Ω → α i} {W : Ω → Y}
    (hU : ∀ i, AEMeasurable (U i) P) (hW : AEMeasurable W P) :
    condEntropyRV2 (fun ω (i : s) ↦ U i.1 ω) W P ≤ ∑ i ∈ s, condEntropyRV2 (U i) W P := by
  let e : ↥s ≃ Fin s.card := s.equivFin
  have hcast : ∀ {a b : ↥s} (hab : a = b) (x : α a.1),
      Equiv.cast (congrArg (fun z : ↥s ↦ α z.1) hab) x ≍ x := by
    rintro a _ rfl x; rfl
  let ePi : (∀ i : s, α i.1) ≃ᵐ (∀ k : Fin s.card, α (e.symm k).1) :=
    ⟨{ toFun := fun f k ↦ f (e.symm k)
       invFun := fun g i ↦ Equiv.cast (congrArg (fun x : ↥s ↦ α x.1) (e.symm_apply_apply i))
         (g (e i))
       left_inv := fun f ↦ funext fun i ↦ eq_of_heq <|
         (hcast (e.symm_apply_apply i) _).trans <| by
           have hcongr : ∀ {a b : ↥s}, a = b → f a ≍ f b := by rintro a _ rfl; rfl
           exact hcongr (e.symm_apply_apply i)
       right_inv := fun g ↦ funext fun k ↦ eq_of_heq <|
         (hcast (e.symm_apply_apply (e.symm k)) _).trans <| by
           have hcongr : ∀ {k₁ k₂ : Fin s.card}, k₁ = k₂ → g k₁ ≍ g k₂ := by rintro a _ rfl; rfl
           exact hcongr (e.apply_symm_apply k) },
      Measurable.of_discrete, Measurable.of_discrete⟩
  have hcomp : condEntropyRV2 (fun ω (i : s) ↦ U i.1 ω) W P =
      condEntropyRV2 (fun ω (k : Fin s.card) ↦ U (e.symm k).1 ω) W P := by
    rw [show (fun ω (k : Fin s.card) ↦ U (e.symm k).1 ω) =
        ePi ∘ fun ω (i : s) ↦ U i.1 ω from rfl]
    exact (condEntropyRV2_comp_equiv_left ePi (AEMeasurable.of_eval fun i ↦ hU i.1) hW).symm
  rw [hcomp]
  refine (condEntropyRV2_pi_fin_le_sum (fun k ↦ hU (e.symm k).1) hW).trans_eq ?_
  rw [← Finset.sum_coe_sort s fun i ↦ condEntropyRV2 (U i) W P]
  exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl

/-- Base-2 subset joint Shannon entropy in bits of coordinate subset `S`. -/
noncomputable def subsetEntropy2 {I : Type*} {X : I → Type*} [∀ i, Fintype (X i)]
    [∀ i, MeasurableSpace (X i)] (μ : Measure (∀ i : I, X i)) (S : Finset I) : ℝ :=
  InformationTheory.subsetEntropyReal μ S / Real.log 2

/-- Definitional unfolding of `subsetEntropy2`. -/
lemma subsetEntropy2_def {I : Type*} {X : I → Type*} [∀ i, Fintype (X i)]
    [∀ i, MeasurableSpace (X i)] (μ : Measure (∀ i : I, X i)) (S : Finset I) :
    subsetEntropy2 μ S = InformationTheory.subsetEntropyReal μ S / Real.log 2 := by
  rfl

/-- **Shearer's Lemma** in bits (`lemma: Shearer`, `main.tex:160-164`): if each coordinate `i : I`
is covered by at least `m > 0` sets among `(S a)_{a ∈ s}`, then
$H_2(\mu) \le \frac{1}{m} \sum_{a \in s} H_2(\mu_S(a))$. -/
theorem shearer_lemma_bits {I α : Type*} [DecidableEq I] [Fintype I] {X : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    (μ : Measure (∀ i : I, X i)) [IsProbabilityMeasure μ] (s : Finset α) (S : α → Finset I)
    {m : ℕ} (hm : 0 < m) (hcov : ∀ i : I, m ≤ (s.filter fun a ↦ i ∈ S a).card) :
    shannonEntropy2 μ ≤ (1 / (m : ℝ)) * ∑ a ∈ s, subsetEntropy2 μ (S a) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsh := InformationTheory.natCast_mul_shannonEntropyReal_le_sum_subsetEntropyReal μ s S hcov
  have hdiv := div_le_div_of_nonneg_right hsh (mul_pos hm_pos log_two_pos).le
  rw [shannonEntropy2_def]
  simp only [subsetEntropy2_def, ← Finset.sum_div]
  calc InformationTheory.shannonEntropyReal μ / Real.log 2
      = ((m : ℝ) * InformationTheory.shannonEntropyReal μ) / ((m : ℝ) * Real.log 2) := by
          field_simp [hm_pos.ne', log_two_pos.ne']
    _ ≤ (∑ a ∈ s, InformationTheory.subsetEntropyReal μ (S a)) / ((m : ℝ) * Real.log 2) := hdiv
    _ = (1 / (m : ℝ)) * ((∑ a ∈ s, InformationTheory.subsetEntropyReal μ (S a)) / Real.log 2) := by
          ring

end BaseTwoEntropy

/-! ### 2. Section 2.3 Binary-Entropy Calculus Lemma -/

section BinaryEntropyCalculus

/-- **Section 2.3 Binary-Entropy Optimization** (`main.tex:210`): for `d ≥ 1` and `x ∈ [0, 1]`,
$$H_2(x) + x \log_2 \frac{2^d}{2^d - 1} \le \log_2(2^{d+1} - 1) - \log_2(2^d - 1),$$
attained at $x_0 = 2^d / (2^{d+1} - 1)$. -/
theorem binEntropy2_add_mul_log2_le {d : ℕ} (hd : 0 < d) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    InformationTheory.binEntropy2 x + x * Real.logb 2 ((2 : ℝ) ^ d / ((2 : ℝ) ^ d - 1)) ≤
      Real.logb 2 ((2 : ℝ) ^ (d + 1) - 1) - Real.logb 2 ((2 : ℝ) ^ d - 1) := by
  let A : ℝ := (2 : ℝ) ^ d
  let B : ℝ := (2 : ℝ) ^ d - 1
  have h2d_ge : (2 : ℝ) ≤ A := by
    dsimp only [A]; exact_mod_cast Nat.le_self_pow hd.ne' 2
  have hA_pos : 0 < A := by linarith
  have hB_pos : 0 < B := by dsimp only [B]; linarith
  have hAB_eq : A + B = (2 : ℝ) ^ (d + 1) - 1 := by dsimp only [A, B]; rw [pow_succ']; ring
  have hAB_pos : 0 < A + B := add_pos hA_pos hB_pos
  let x₀ : ℝ := A / (A + B)
  have hx₀_pos : 0 < x₀ := div_pos hA_pos hAB_pos
  have hx₀_lt_one : x₀ < 1 := (div_lt_one hAB_pos).mpr (by linarith)
  let g : ℝ → ℝ := fun t ↦ Real.binEntropy t + t * Real.log (A / B)
  have hg_cont : Continuous g := Real.binEntropy_continuous.add (continuous_id.mul continuous_const)
  have hg_deriv : ∀ {t : ℝ}, t ≠ 0 → t ≠ 1 →
      HasDerivAt g (Real.log (((1 - t) * A) / (t * B))) t := fun {t} ht0 ht1 ↦ by
    have hlog_eq : Real.log (1 - t) - Real.log t + Real.log (A / B) =
        Real.log (((1 - t) * A) / (t * B)) := by
      have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.symm
      rw [Real.log_div (mul_ne_zero h1t hA_pos.ne') (mul_ne_zero ht0 hB_pos.ne'),
        Real.log_mul h1t hA_pos.ne', Real.log_mul ht0 hB_pos.ne',
        Real.log_div hA_pos.ne' hB_pos.ne']
      ring
    rw [← hlog_eq]
    exact (Real.hasDerivAt_binEntropy ht0 ht1).add
      (by simpa using (hasDerivAt_id t).mul_const (Real.log (A / B)))
  have hmono : MonotoneOn g (Set.Icc (0 : ℝ) x₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x₀) hg_cont.continuousOn (fun t ht ↦ ?_)
      (fun t ht ↦ ?_)
    · rw [interior_Icc] at ht
      exact (hg_deriv ht.1.ne' (ht.2.trans hx₀_lt_one).ne).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht
      rw [(hg_deriv ht.1.ne' (ht.2.trans hx₀_lt_one).ne).deriv]
      refine Real.log_nonneg ((one_le_div (mul_pos ht.1 hB_pos)).mpr ?_)
      have htx : t * (A + B) ≤ A := (le_div_iff₀ hAB_pos).mp ht.2.le
      linarith
  have hanti : AntitoneOn g (Set.Icc x₀ (1 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc x₀ 1) hg_cont.continuousOn (fun t ht ↦ ?_)
      (fun t ht ↦ ?_)
    · rw [interior_Icc] at ht
      exact (hg_deriv (hx₀_pos.trans ht.1).ne' ht.2.ne).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht
      have ht0 : 0 < t := hx₀_pos.trans ht.1
      have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
      rw [(hg_deriv ht0.ne' ht.2.ne).deriv]
      refine Real.log_nonpos (div_pos (mul_pos ht1 hA_pos) (mul_pos ht0 hB_pos)).le ?_
      rw [div_le_one (mul_pos ht0 hB_pos)]
      have htx : A ≤ t * (A + B) := (div_le_iff₀ hAB_pos).mp ht.1.le
      linarith
  have hgx_le : g x ≤ g x₀ := by
    rcases le_total x x₀ with h | h
    · exact hmono ⟨hx0, h⟩ ⟨hx₀_pos.le, le_rfl⟩ h
    · exact hanti ⟨le_rfl, hx₀_lt_one.le⟩ ⟨h, hx1⟩ h
  have hgx₀ : g x₀ = Real.log (A + B) - Real.log B := by
    have h1x₀ : 1 - x₀ = B / (A + B) := by dsimp only [x₀]; field_simp [hAB_pos.ne']; ring
    dsimp only [g]
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog, h1x₀]
    dsimp only [x₀]
    rw [Real.log_div hA_pos.ne' hAB_pos.ne', Real.log_div hB_pos.ne' hAB_pos.ne',
      Real.log_div hA_pos.ne' hB_pos.ne']
    calc -(A / (A + B)) * (Real.log A - Real.log (A + B)) +
          -(B / (A + B)) * (Real.log B - Real.log (A + B)) +
          A / (A + B) * (Real.log A - Real.log B)
        = (A / (A + B) + B / (A + B)) * (Real.log (A + B) - Real.log B) := by ring
      _ = Real.log (A + B) - Real.log B := by rw [← add_div, div_self hAB_pos.ne', one_mul]
  rw [hgx₀, hAB_eq] at hgx_le
  have hdiv := div_le_div_of_nonneg_right hgx_le log_two_pos.le
  rw [InformationTheory.binEntropy2_def, Real.logb, Real.logb, Real.logb]
  dsimp only [g, A, B] at hdiv
  simpa only [add_div, sub_div, mul_div_assoc] using hdiv

end BinaryEntropyCalculus

/-! ### 3. Uniform Independent-Set Space and Neighborhood Events -/

section KahnEntropySetup

variable {V : Type*}

/-- Uniform probability mass function on the nonempty finite collection `G.indepFinsets`. -/
noncomputable def indepUniformPMF [Fintype V] (G : SimpleGraph V) : PMF ↥G.indepFinsets :=
  @PMF.uniformFintype ↥G.indepFinsets inferInstance ⟨⟨∅, G.empty_mem_indepFinsets⟩⟩

/-- Definitional unfolding of `indepUniformPMF`. -/
lemma indepUniformPMF_def [Fintype V] (G : SimpleGraph V) :
    indepUniformPMF G =
      @PMF.uniformFintype ↥G.indepFinsets inferInstance ⟨⟨∅, G.empty_mem_indepFinsets⟩⟩ := by
  rfl

/-- Uniform probability measure on `↥G.indepFinsets`. -/
noncomputable def indepUniformMeasure [Fintype V] (G : SimpleGraph V) :
    Measure ↥G.indepFinsets :=
  (indepUniformPMF G).toMeasure

/-- Definitional unfolding of `indepUniformMeasure`. -/
lemma indepUniformMeasure_def [Fintype V] (G : SimpleGraph V) :
    indepUniformMeasure G = (indepUniformPMF G).toMeasure := by
  rfl

lemma isProbabilityMeasure_indepUniformMeasure [Fintype V] (G : SimpleGraph V) :
    IsProbabilityMeasure (indepUniformMeasure G) := by
  rw [indepUniformMeasure_def]
  infer_instance

private lemma indepUniformMeasure_real_finset [Fintype V] (G : SimpleGraph V)
    (s : Finset ↥G.indepFinsets) :
    (indepUniformMeasure G).real (s : Set ↥G.indepFinsets) =
      (s.card : ℝ) / (G.merrifieldSimmonsIndex : ℝ) := by
  have : Nonempty ↥G.indepFinsets := ⟨⟨∅, G.empty_mem_indepFinsets⟩⟩
  rw [indepUniformMeasure_def, Measure.real, PMF.toMeasure_apply_finset]
  have hconst : ∀ x ∈ s, (indepUniformPMF G) x = (G.merrifieldSimmonsIndex : ℝ≥0∞)⁻¹ := by
    intro x _
    rw [indepUniformPMF_def, PMF.uniformFintype_apply, Fintype.card_coe,
      G.merrifieldSimmonsIndex_def]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv]

/-- Base-2 Shannon entropy of a uniformly chosen independent set equals $\log_2 i(G)$
(`main.tex:172`). -/
lemma shannonEntropyRV2_id_indepUniformMeasure [Fintype V] (G : SimpleGraph V) :
    shannonEntropyRV2 id (indepUniformMeasure G) =
      Real.logb 2 (G.merrifieldSimmonsIndex : ℝ) := by
  have : Nonempty ↥G.indepFinsets := ⟨⟨∅, G.empty_mem_indepFinsets⟩⟩
  rw [shannonEntropyRV2_id_eq, indepUniformMeasure_def, indepUniformPMF_def,
    shannonEntropy2_uniformFintype, Fintype.card_coe, G.merrifieldSimmonsIndex_def]

/-- Indicator random variable $\mathbf{1}_v(I) = \mathrm{decide}(v \in I)$ (`main.tex:175`). -/
noncomputable def indV [Fintype V] (G : SimpleGraph V) (v : V) (I : ↥G.indepFinsets) : Bool :=
  by classical exact decide (v ∈ I.1)

@[simp]
lemma indV_eq_true_iff [Fintype V] (G : SimpleGraph V) (v : V) (I : ↥G.indepFinsets) :
    indV G v I = true ↔ v ∈ I.1 := by
  classical simp [indV]

/-- Restriction $I \cap S$ of an independent set `I` to a vertex subset `S : Finset V`
(`main.tex:176, 189`). -/
noncomputable def partInd [Fintype V] (G : SimpleGraph V) (S : Finset V)
    (I : ↥G.indepFinsets) : Finset V :=
  by classical exact I.1 ∩ S

@[simp]
lemma mem_partInd [Fintype V] (G : SimpleGraph V) (S : Finset V) (I : ↥G.indepFinsets)
    (u : V) :
    u ∈ partInd G S I ↔ u ∈ I.1 ∧ u ∈ S := by
  classical simp [partInd]

@[simp]
lemma partInd_eq_empty_iff [Fintype V] (G : SimpleGraph V) (S : Finset V) (I : ↥G.indepFinsets) :
    partInd G S I = ∅ ↔ Disjoint I.1 S := by
  rw [Finset.eq_empty_iff_forall_notMem, Finset.disjoint_left]
  simp only [mem_partInd, not_and]

/-- Indicator of the event $Q_v = \{I \cap N(v) = \emptyset\}$ (`main.tex:182`). -/
noncomputable def noNeighborInd [Fintype V] (G : SimpleGraph V) [G.LocallyFinite] (v : V)
    (I : ↥G.indepFinsets) : Bool :=
  by classical exact decide (Disjoint I.1 (G.neighborFinset v))

@[simp]
lemma noNeighborInd_eq_true_iff [Fintype V] (G : SimpleGraph V) [G.LocallyFinite] (v : V)
    (I : ↥G.indepFinsets) :
    noNeighborInd G v I = true ↔ Disjoint I.1 (G.neighborFinset v) := by
  classical simp [noNeighborInd]

/-- Probability $q(v) = \Pr[Q_v]$ that no neighbor of `v` belongs to the uniformly chosen
independent set (`main.tex:181`). -/
noncomputable def noNeighborProb [Fintype V] (G : SimpleGraph V) [G.LocallyFinite] (v : V) : ℝ :=
  (indepUniformMeasure G).real {I | noNeighborInd G v I = true}

/-- Definitional unfolding of `noNeighborProb`. -/
lemma noNeighborProb_def [Fintype V] (G : SimpleGraph V) [G.LocallyFinite] (v : V) :
    noNeighborProb G v = (indepUniformMeasure G).real {I | noNeighborInd G v I = true} := by
  rfl

lemma noNeighborProb_nonneg [Fintype V] (G : SimpleGraph V) [G.LocallyFinite] (v : V) :
    0 ≤ noNeighborProb G v :=
  measureReal_nonneg

lemma noNeighborProb_le_one [Fintype V] (G : SimpleGraph V) [G.LocallyFinite] (v : V) :
    noNeighborProb G v ≤ 1 := by
  have := isProbabilityMeasure_indepUniformMeasure G
  rw [noNeighborProb_def]
  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

private lemma noNeighborInd_eq_true_of_indV [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    {v : V} {I : ↥G.indepFinsets} (hv : indV G v I = true) :
    noNeighborInd G v I = true := by
  rw [indV_eq_true_iff] at hv
  rw [noNeighborInd_eq_true_iff, Finset.disjoint_left]
  intro w hwI hwn
  have hadj : G.Adj v w := (mem_neighborFinset G v w).mp hwn
  exact ((G.mem_indepFinsets I.1).mp I.2) hv hwI (G.ne_of_adj hadj) hadj

private noncomputable def toggleVertex [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (v : V) (I : ↥G.indepFinsets) : ↥G.indepFinsets :=
  if hv : v ∈ I.1 then
    ⟨I.1.erase v, (G.mem_indepFinsets _).mpr fun x hx y hy hne hadj ↦
      (G.mem_indepFinsets I.1).mp I.2
        (Finset.erase_subset v I.1 hx) (Finset.erase_subset v I.1 hy) hne hadj⟩
  else if hdisj : Disjoint I.1 (G.neighborFinset v) then
    ⟨insert v I.1, (G.mem_indepFinsets _).mpr fun x hx y hy hne hadj ↦ by
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with rfl | hxI <;> rcases hy with rfl | hyI
      · exact False.elim (hne rfl)
      · exact Finset.disjoint_left.mp hdisj hyI ((mem_neighborFinset G x y).mpr hadj)
      · exact Finset.disjoint_left.mp hdisj hxI ((mem_neighborFinset G y x).mpr hadj.symm)
      · exact (G.mem_indepFinsets I.1).mp I.2 hxI hyI hne hadj⟩
  else I

private lemma toggleVertex_preserves [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (v : V) {I : ↥G.indepFinsets} (hQ : noNeighborInd G v I = true) :
    noNeighborInd G v (toggleVertex G v I) = true ∧
      indV G v (toggleVertex G v I) = !(indV G v I) ∧
      toggleVertex G v (toggleVertex G v I) = I := by
  have hdisj : Disjoint I.1 (G.neighborFinset v) := (noNeighborInd_eq_true_iff G v I).mp hQ
  have hv_not_N : v ∉ G.neighborFinset v := fun h ↦
    G.loopless.irrefl v ((mem_neighborFinset G v v).mp h)
  by_cases hv : v ∈ I.1
  · have htog : (toggleVertex G v I).1 = I.1.erase v := by
      dsimp only [toggleVertex]; split_ifs; rfl
    have hdisj' : Disjoint (I.1.erase v) (G.neighborFinset v) :=
      Finset.disjoint_of_subset_left (Finset.erase_subset v I.1) hdisj
    refine ⟨(noNeighborInd_eq_true_iff _ _ _).mpr (htog ▸ hdisj'), ?_, Subtype.ext ?_⟩
    · have h1 : indV G v I = true := (indV_eq_true_iff G v I).mpr hv
      have h2 : indV G v (toggleVertex G v I) = false := Bool.eq_false_iff.mpr (by
        rw [ne_eq, indV_eq_true_iff, htog]; exact Finset.notMem_erase v I.1)
      rw [h1, h2]; rfl
    · have hnot : v ∉ (toggleVertex G v I).1 := htog ▸ Finset.notMem_erase v I.1
      have hdisj2 : Disjoint (toggleVertex G v I).1 (G.neighborFinset v) := htog ▸ hdisj'
      nth_rw 1 [toggleVertex]
      split_ifs; dsimp only; rw [htog, Finset.insert_erase hv]
  · have htog : (toggleVertex G v I).1 = insert v I.1 := by
      dsimp only [toggleVertex]
      split_ifs; rfl
    have hdisj' : Disjoint (insert v I.1) (G.neighborFinset v) :=
      Finset.disjoint_insert_left.mpr ⟨hv_not_N, hdisj⟩
    refine ⟨(noNeighborInd_eq_true_iff _ _ _).mpr (htog ▸ hdisj'), ?_, Subtype.ext ?_⟩
    · have h1 : indV G v I = false :=
        Bool.eq_false_iff.mpr (by rw [ne_eq, indV_eq_true_iff]; exact hv)
      have h2 : indV G v (toggleVertex G v I) = true :=
        (indV_eq_true_iff G v _).mpr (htog ▸ Finset.mem_insert_self v I.1)
      rw [h1, h2]; rfl
    · have hmem2 : v ∈ (toggleVertex G v I).1 := htog ▸ Finset.mem_insert_self v I.1
      nth_rw 1 [toggleVertex]
      split_ifs; dsimp only; rw [htog, Finset.erase_insert hv]

/-- **Section 2.3 Toggling Entropy Identity** (`main.tex:192, 194`):
$H_2(\mathbf{1}_v \mid \mathbf{1}_{Q_v}) = q(v)$. -/
theorem condEntropyRV2_indV_noNeighborInd [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    (v : V) :
    condEntropyRV2 (indV G v) (noNeighborInd G v) (indepUniformMeasure G) = noNeighborProb G v := by
  classical
  let P := indepUniformMeasure G
  have := isProbabilityMeasure_indepUniformMeasure G
  let ρ := P.map fun I ↦ (indV G v I, noNeighborInd G v I)
  have hsnd : ρ.snd = P.map (noNeighborInd G v) :=
    Measure.snd_map_prodMk₀ Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  have hjoint : ∀ a b : Bool,
      ρ.real {(a, b)} = P.real {I | indV G v I = a ∧ noNeighborInd G v I = b} := fun a b ↦ by
    rw [Measure.real, Measure.map_apply (Measurable.of_discrete.prodMk Measurable.of_discrete)
      (measurableSet_singleton (a, b)), Measure.real]
    congr 2; ext I; simp [Prod.ext_iff]
  have hm_snd : ∀ b : Bool, ρ.snd.real {b} = P.real {I | noNeighborInd G v I = b} := fun b ↦ by
    rw [hsnd, Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton b),
      Measure.real]
    rfl
  let q := noNeighborProb G v
  have hqt : ρ.snd.real {true} = q := hm_snd true
  have hqf : ρ.snd.real {false} = 1 - q := by
    rw [hm_snd false]
    have hpart : ({I : ↥G.indepFinsets | noNeighborInd G v I = true} : Set _) ∪
        {I | noNeighborInd G v I = false} = Set.univ := by
      ext I; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      cases noNeighborInd G v I <;> simp
    have hdisj : Disjoint ({I : ↥G.indepFinsets | noNeighborInd G v I = true} : Set _)
        {I | noNeighborInd G v I = false} := Set.disjoint_left.mpr fun I h1 h2 ↦ by
      simp only [Set.mem_ofPred_eq] at h1 h2; exact absurd (h1.symm.trans h2) (by decide)
    have hadd := measureReal_union (μ := P) hdisj MeasurableSet.of_discrete
      (measure_ne_top P _) (measure_ne_top P _)
    rw [hpart, probReal_univ] at hadd
    linarith [noNeighborProb_def G v]
  have htf : ρ.real {(true, false)} = 0 := by
    rw [hjoint true false,
      show {I : ↥G.indepFinsets | indV G v I = true ∧ noNeighborInd G v I = false} = ∅ from by
        ext I; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hI hQ; exact absurd ((noNeighborInd_eq_true_of_indV hI).symm.trans hQ) (by decide),
      measureReal_empty]
  have hff : ρ.real {(false, false)} = 1 - q := by
    rw [hjoint false false, ← hqf, hm_snd false]
    congr 2; ext I; simp only [and_iff_right_iff_imp]
    intro hQ; rw [Bool.eq_false_iff, ne_eq]
    intro hI; exact absurd ((noNeighborInd_eq_true_of_indV hI).symm.trans hQ) (by decide)
  let sTT := Finset.univ.filter fun I : ↥G.indepFinsets ↦
    indV G v I = true ∧ noNeighborInd G v I = true
  let sFT := Finset.univ.filter fun I : ↥G.indepFinsets ↦
    indV G v I = false ∧ noNeighborInd G v I = true
  have hcard_eq : sTT.card = sFT.card := by
    refine Finset.card_bij (fun I _ ↦ toggleVertex G v I) (fun I hI ↦ ?_)
      (fun I₁ hI₁ I₂ hI₂ heq ↦ ?_) (fun J hJ ↦ ?_)
    · rcases (Finset.mem_filter.mp hI).2 with ⟨h1, h2⟩
      obtain ⟨hQ', hI', _⟩ := toggleVertex_preserves G v h2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hI', h1], hQ'⟩
    · have := congrArg (toggleVertex G v) heq
      rwa [(toggleVertex_preserves G v (Finset.mem_filter.mp hI₁).2.2).2.2,
        (toggleVertex_preserves G v (Finset.mem_filter.mp hI₂).2.2).2.2] at this
    · rcases (Finset.mem_filter.mp hJ).2 with ⟨h1, h2⟩
      obtain ⟨hQ', hI', hinv⟩ := toggleVertex_preserves G v h2
      exact ⟨toggleVertex G v J, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hI', h1], hQ'⟩,
        hinv⟩
  have htt_eq_ft : ρ.real {(true, true)} = ρ.real {(false, true)} := by
    rw [hjoint true true, hjoint false true,
      show {I | indV G v I = true ∧ noNeighborInd G v I = true} = (sTT : Set _) from by
        ext; simp [sTT],
      show {I | indV G v I = false ∧ noNeighborInd G v I = true} = (sFT : Set _) from by
        ext; simp [sFT],
      indepUniformMeasure_real_finset, indepUniformMeasure_real_finset, hcard_eq]
  have hsum_true : ρ.real {(true, true)} + ρ.real {(false, true)} = q := by
    rw [← hqt, hm_snd true, hjoint true true, hjoint false true]
    have hdisj : Disjoint
        ({I : ↥G.indepFinsets | indV G v I = true ∧ noNeighborInd G v I = true} : Set _)
        {I | indV G v I = false ∧ noNeighborInd G v I = true} := Set.disjoint_left.mpr fun I h1 h2 ↦
      by simp only [Set.mem_ofPred_eq] at h1 h2; exact absurd (h1.1.symm.trans h2.1) (by decide)
    rw [← measureReal_union (μ := P) hdisj MeasurableSet.of_discrete
      (measure_ne_top P _) (measure_ne_top P _)]
    congr 2; ext I; simp only [Set.mem_union, Set.mem_ofPred_eq]
    cases indV G v I <;> simp
  have htt : ρ.real {(true, true)} = q / 2 := by linarith
  have hft : ρ.real {(false, true)} = q / 2 := by linarith
  rw [condEntropyRV2_eq_sum]
  change (∑ y : Bool, ∑ x : Bool,
    ρ.real {(x, y)} * Real.logb 2 (ρ.snd.real {y} / ρ.real {(x, y)})) = q
  rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool, htf, hff, hqf, htt, hft, hqt]
  have hfalse : (1 - q) * Real.logb 2 ((1 - q) / (1 - q)) = 0 := by
    by_cases h1q : 1 - q = 0 <;> simp [h1q]
  have htrue : (q / 2) * Real.logb 2 (q / (q / 2)) = q / 2 := by
    by_cases hq0 : q = 0
    · simp [hq0]
    · rw [show q / (q / 2) = 2 by field_simp [hq0], Real.logb_self_eq_one one_lt_two, mul_one]
  rw [zero_mul, zero_add, hfalse, htrue]; ring

/-- Binary entropy of the neighborhood-disjointness indicator $Q_v$:
$H_2(\mathbf{1}_{Q_v}) = H_2(q(v))$ (`main.tex:200`). -/
lemma shannonEntropyRV2_noNeighborInd [Fintype V] (G : SimpleGraph V) [G.LocallyFinite] (v : V) :
    shannonEntropyRV2 (noNeighborInd G v) (indepUniformMeasure G) =
      InformationTheory.binEntropy2 (noNeighborProb G v) := by
  let p := indepUniformPMF G
  have hm : p.toMeasure.map (noNeighborInd G v) = (p.map (noNeighborInd G v)).toMeasure :=
    PMF.toMeasure_map (noNeighborInd G v) p Measurable.of_discrete
  have hmap_true : ((p.map (noNeighborInd G v)) true).toReal = noNeighborProb G v := by
    rw [noNeighborProb_def, indepUniformMeasure_def, Measure.real,
      show {I : ↥G.indepFinsets | noNeighborInd G v I = true} = noNeighborInd G v ⁻¹' {true} from
        rfl,
      ← Measure.map_apply Measurable.of_discrete (measurableSet_singleton true)]
    change ((p.map (noNeighborInd G v)) true).toReal =
      (p.toMeasure.map (noNeighborInd G v) {true}).toReal
    rw [hm, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton true)]
  rw [shannonEntropyRV2_def, InformationTheory.shannonEntropyRVReal_def, indepUniformMeasure_def]
  change InformationTheory.shannonEntropyReal (p.toMeasure.map (noNeighborInd G v)) / Real.log 2 =
    InformationTheory.binEntropy2 (noNeighborProb G v)
  rw [hm, InformationTheory.shannonEntropyReal_toMeasure,
    ← InformationTheory.toReal_pmfShannonEntropy, InformationTheory.pmfShannonEntropy_bool,
    ENNReal.toReal_ofReal (Real.binEntropy_nonneg (by positivity)
      (ENNReal.toReal_mono ENNReal.one_ne_top ((p.map (noNeighborInd G v)).coe_le_one true))),
    hmap_true, InformationTheory.binEntropy2_def]

/-- Conditional neighborhood entropy bound (`main.tex:200-201`):
$H_2(X_v \mid \mathbf{1}_{Q_v}) \le (1 - q(v)) \log_2(2^d - 1)$. -/
lemma condEntropyRV2_neighborInd_le [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    {d : ℕ} {v : V} (hdeg : G.degree v = d) :
    condEntropyRV2 (partInd G (G.neighborFinset v)) (noNeighborInd G v) (indepUniformMeasure G) ≤
      (1 - noNeighborProb G v) * Real.logb 2 ((2 : ℝ) ^ d - 1) := by
  classical
  let P := indepUniformMeasure G
  let p := indepUniformPMF G
  have hP : P = p.toMeasure := indepUniformMeasure_def G
  have := isProbabilityMeasure_indepUniformMeasure G
  let Xv := partInd G (G.neighborFinset v)
  let Qv := noNeighborInd G v
  let f : Finset V → Bool := fun A ↦ decide (A = ∅)
  have hf_comp : f ∘ Xv = Qv := funext fun I ↦ by
    simp only [Function.comp_apply, f, Xv, Qv]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, partInd_eq_empty_iff, noNeighborInd_eq_true_iff]
  have hchain := shannonEntropyRV2_prod_eq_right (U := Xv) (V := Qv) (P := P)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  have hprod_eq : shannonEntropyRV2 (fun I ↦ (Xv I, Qv I)) P = shannonEntropyRV2 Xv P := by
    rw [show (fun I ↦ (Xv I, Qv I)) = (fun A ↦ (A, f A)) ∘ Xv by
      funext I; simp [← hf_comp]]
    exact shannonEntropyRV2_comp_of_injective Measurable.of_discrete.aemeasurable
      (fun _ _ h ↦ congrArg Prod.fst h) Measurable.of_discrete
  have hcond_eq : condEntropyRV2 Xv Qv P = shannonEntropyRV2 Xv P - shannonEntropyRV2 Qv P := by
    linarith [hchain, hprod_eq]
  let pX : PMF (Finset V) := p.map Xv
  have hpXf : pX.map f = p.map Qv := by rw [PMF.map_comp, hf_comp]
  have hX_ent : shannonEntropyRV2 Xv P =
      InformationTheory.pmfShannonEntropyReal pX / Real.log 2 := by
    rw [shannonEntropyRV2_def, InformationTheory.shannonEntropyRVReal_def, hP,
      PMF.toMeasure_map Xv p Measurable.of_discrete, InformationTheory.shannonEntropyReal_toMeasure]
  have hQ_ent : shannonEntropyRV2 Qv P =
      InformationTheory.pmfShannonEntropyReal (pX.map f) / Real.log 2 := by
    rw [shannonEntropyRV2_def, InformationTheory.shannonEntropyRVReal_def, hP, hpXf,
      PMF.toMeasure_map Qv p Measurable.of_discrete, InformationTheory.shannonEntropyReal_toMeasure]
  have hgrp := InformationTheory.pmfShannonEntropyReal_grouping pX f
  have htrue_zero : (if hy : pX.map f true ≠ 0 then
      (pX.map f true).toReal * InformationTheory.pmfShannonEntropyReal (pX.fiberCond f true hy)
      else 0) = 0 := by
    split_ifs with hy
    · have hle0 : InformationTheory.pmfShannonEntropyReal (pX.fiberCond f true hy) ≤ 0 := by
        simpa using pmfShannonEntropyReal_le_log_of_support_subset (pX.fiberCond f true hy) {∅}
          fun A hA ↦ by
            simp only [PMF.support_fiberCond, Set.mem_inter_iff, Set.mem_preimage,
              Set.mem_singleton_iff, f, decide_eq_true_eq] at hA
            exact Finset.mem_coe.mpr (Finset.mem_singleton.mpr hA.1)
      have h0 := le_antisymm hle0 (InformationTheory.pmfShannonEntropyReal_nonneg _)
      rw [h0, mul_zero]
    · rfl
  have hmap_true : ((pX.map f) true).toReal = noNeighborProb G v := by
    have hm : p.toMeasure.map Qv = (p.map Qv).toMeasure :=
      PMF.toMeasure_map Qv p Measurable.of_discrete
    rw [hpXf, noNeighborProb_def, indepUniformMeasure_def, Measure.real,
      show {I : ↥G.indepFinsets | Qv I = true} = Qv ⁻¹' {true} from rfl,
      ← Measure.map_apply Measurable.of_discrete (measurableSet_singleton true)]
    change ((p.map Qv) true).toReal = (p.toMeasure.map Qv {true}).toReal
    rw [hm, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton true)]
  have hmap_false : ((pX.map f) false).toReal = 1 - noNeighborProb G v := by
    have htsum := (pX.map f).tsum_coe
    rw [tsum_fintype, Fintype.sum_bool] at htsum
    have hsum : ((pX.map f) true).toReal + ((pX.map f) false).toReal = 1 := by
      have h1 := congrArg ENNReal.toReal htsum
      rwa [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
        ENNReal.toReal_one] at h1
    linarith
  let cand : Finset (Finset V) := (G.neighborFinset v).powerset.erase ∅
  have hcand_card : (cand.card : ℝ) = (2 : ℝ) ^ d - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_powerset.mpr (Finset.empty_subset _)),
      Finset.card_powerset, G.card_neighborFinset_eq_degree, hdeg,
      Nat.cast_sub (Nat.one_le_pow _ _ (by decide)), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hfalse_le : (if hy : pX.map f false ≠ 0 then
      (pX.map f false).toReal * InformationTheory.pmfShannonEntropyReal (pX.fiberCond f false hy)
      else 0) ≤ (1 - noNeighborProb G v) * Real.log ((2 : ℝ) ^ d - 1) := by
    split_ifs with hy
    · rw [hmap_false, ← hcand_card]
      refine mul_le_mul_of_nonneg_left
        (pmfShannonEntropyReal_le_log_of_support_subset _ cand fun A hA ↦ ?_)
        (sub_nonneg.mpr (noNeighborProb_le_one G v))
      rw [PMF.support_fiberCond, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff] at hA
      have hAne : A ≠ ∅ := by simpa [f] using hA.1
      obtain ⟨I, _, hIA⟩ := (PMF.mem_support_map_iff Xv p A).mp hA.2
      exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hAne, Finset.mem_powerset.mpr fun w hw ↦ by
        rw [← hIA] at hw
        exact (mem_partInd G (G.neighborFinset v) I w).mp hw |>.2⟩)
    · push Not at hy
      have hq1 : 1 - noNeighborProb G v = 0 := by rw [← hmap_false, hy]; simp
      simp [hq1]
  have hdiff_le : InformationTheory.pmfShannonEntropyReal pX -
      InformationTheory.pmfShannonEntropyReal (pX.map f) ≤
      (1 - noNeighborProb G v) * Real.log ((2 : ℝ) ^ d - 1) := by
    rw [hgrp, Fintype.sum_bool, htrue_zero, zero_add]
    linarith
  rw [hcond_eq, hX_ent, hQ_ent, ← sub_div, Real.logb, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hdiff_le log_two_pos.le

end KahnEntropySetup

/-! ### 4. Entropy Chains and Kahn's Theorem (`thm:Kahn`) -/

section KahnMainProof

variable {V : Type*}

private lemma bipartite_regular_finset_parts [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ} (hd : 0 < d)
    (hreg : G.IsRegularOfDegree d) {EF OF : Finset V}
    (hbip : G.IsBipartiteWith (EF : Set V) (OF : Set V)) :
    Disjoint EF OF ∧ EF ∪ OF = Finset.univ ∧
      (∀ v ∈ EF, G.neighborFinset v ⊆ OF) ∧
      (∀ u ∈ OF, (EF.filter fun v ↦ u ∈ G.neighborFinset v).card = d) ∧
      2 * EF.card = Fintype.card V := by
  have hcov_univ : ∀ v : V, v ∈ EF ∨ v ∈ OF := fun v ↦ by
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [G.card_neighborFinset_eq_degree, hreg v]; exact hd)
    exact hbip.mem_of_adj ((mem_neighborFinset G v w).mp hw) |>.elim
      (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
  have hdisj : Disjoint EF OF := Finset.disjoint_coe.mp hbip.disjoint
  have hunion : EF ∪ OF = Finset.univ := by ext v; simp [hcov_univ v]
  have hsub : ∀ v ∈ EF, G.neighborFinset v ⊆ OF := fun v hv u hu ↦
    hbip.mem_of_mem_adj hv ((mem_neighborFinset G v u).mp hu)
  have hcov_O : ∀ u ∈ OF, (EF.filter fun v ↦ u ∈ G.neighborFinset v).card = d := fun u hu ↦ by
    have heq : (EF.filter fun v ↦ u ∈ G.neighborFinset v) = G.neighborFinset u := by
      ext v
      simp only [Finset.mem_filter, mem_neighborFinset, adj_comm]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hbip.mem_of_mem_adj' hu h.symm, h⟩⟩
    rw [heq, G.card_neighborFinset_eq_degree, hreg u]
  have hcard_EF : 2 * EF.card = Fintype.card V := by
    have hdbl : ∑ u ∈ OF, (EF.filter fun v ↦ u ∈ G.neighborFinset v).card =
        ∑ v ∈ EF, (G.neighborFinset v).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hs : G.neighborFinset v = OF.filter (· ∈ G.neighborFinset v) := by
        ext u; simp only [Finset.mem_filter, iff_and_self]; exact fun hu ↦ hsub v hv hu
      conv_rhs => rw [hs, Finset.card_filter]
    have h1 : ∑ u ∈ OF, (EF.filter fun v ↦ u ∈ G.neighborFinset v).card = OF.card * d := by
      rw [Finset.sum_congr rfl fun u hu ↦ hcov_O u hu, Finset.sum_const, smul_eq_mul]
    have h2 : ∑ v ∈ EF, (G.neighborFinset v).card = EF.card * d := by
      rw [Finset.sum_congr rfl fun v _ ↦ by rw [G.card_neighborFinset_eq_degree, hreg v],
        Finset.sum_const, smul_eq_mul]
    have hOE : OF.card = EF.card :=
      Nat.eq_of_mul_eq_mul_right hd (h1.symm.trans (hdbl.trans h2))
    have htot : OF.card + EF.card = Fintype.card V := by
      rw [← Finset.card_union_of_disjoint hdisj.symm, Finset.union_comm OF EF, hunion,
        Finset.card_univ]
    omega
  exact ⟨hdisj, hunion, hsub, hcov_O, hcard_EF⟩

/-- **First Entropy Chain** (`main.tex:189-192`):
$H_2(I) \le H_2(I \cap \mathcal{O}) + \sum_{v \in \mathcal{E}} q(v)$. -/
theorem kahn_entropy_chain_one [Fintype V] {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ}
    (hd : 0 < d) (hreg : G.IsRegularOfDegree d) {EF OF : Finset V}
    (hbip : G.IsBipartiteWith (EF : Set V) (OF : Set V)) :
    shannonEntropyRV2 id (indepUniformMeasure G) ≤
      shannonEntropyRV2 (partInd G OF) (indepUniformMeasure G) +
        ∑ v ∈ EF, noNeighborProb G v := by
  classical
  let P := indepUniformMeasure G
  have := isProbabilityMeasure_indepUniformMeasure G
  obtain ⟨_, hunion, hsub, _, _⟩ := bipartite_regular_finset_parts hd hreg hbip
  let splitPair : ↥G.indepFinsets → Finset V × Finset V := fun I ↦ (partInd G EF I, partInd G OF I)
  have hsplit_inj : Function.Injective splitPair := fun I₁ I₂ heq ↦
    Subtype.ext <| Finset.ext fun x ↦
      (Finset.mem_union.mp (hunion.symm ▸ Finset.mem_univ x)).elim
        (fun hxE ↦ by simpa [splitPair, hxE] using Finset.ext_iff.mp (congrArg Prod.fst heq) x)
        (fun hxO ↦ by simpa [splitPair, hxO] using Finset.ext_iff.mp (congrArg Prod.snd heq) x)
  have hId : shannonEntropyRV2 id P = shannonEntropyRV2 splitPair P :=
    (shannonEntropyRV2_comp_of_injective (U := id) (f := splitPair)
      Measurable.of_discrete.aemeasurable hsplit_inj Measurable.of_discrete).symm
  have hchain := shannonEntropyRV2_prod_eq_right (U := partInd G EF) (V := partInd G OF) (P := P)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  let toEF : (↥EF → Bool) → Finset V :=
    fun f ↦ (Finset.univ.filter fun v : ↥EF ↦ f v = true).image Subtype.val
  have htoEF_inj : Function.Injective toEF := fun f₁ f₂ heq ↦ funext fun ⟨v, hv⟩ ↦ by
    have hmem : v ∈ toEF f₁ ↔ v ∈ toEF f₂ := by rw [heq]
    simp only [toEF, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Subtype.exists, exists_and_right, exists_eq_right, hv, exists_true_left] at hmem
    cases hf1 : f₁ ⟨v, hv⟩ <;> cases hf2 : f₂ ⟨v, hv⟩ <;> simp_all
  let vecE : ↥G.indepFinsets → (↥EF → Bool) := fun I v ↦ indV G v.1 I
  have hvecE_comp : toEF ∘ vecE = partInd G EF := funext fun I ↦ Finset.ext fun v ↦ by
    simp [toEF, vecE, and_comm]
  have hcond_eq : condEntropyRV2 (partInd G EF) (partInd G OF) P =
      condEntropyRV2 vecE (partInd G OF) P := by
    rw [← hvecE_comp]
    exact condEntropyRV2_comp_of_injective_left Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable htoEF_inj Measurable.of_discrete
  have hsubadd : condEntropyRV2 vecE (partInd G OF) P ≤
      ∑ v ∈ EF, condEntropyRV2 (indV G v) (partInd G OF) P :=
    condEntropyRV2_pi_finset_le_sum EF (U := fun v I ↦ indV G v I)
      (fun _ ↦ Measurable.of_discrete.aemeasurable) Measurable.of_discrete.aemeasurable
  have hdp : ∀ v ∈ EF,
      condEntropyRV2 (indV G v) (partInd G OF) P ≤
        condEntropyRV2 (indV G v) (noNeighborInd G v) P := fun v hv ↦ by
    let g : Finset V → Bool := fun A ↦ decide (Disjoint A (G.neighborFinset v))
    have hg_comp : g ∘ partInd G OF = noNeighborInd G v := funext fun I ↦ by
      simp only [Function.comp_apply, g]
      rw [Bool.eq_iff_iff, decide_eq_true_eq, noNeighborInd_eq_true_iff]
      simp_rw [Finset.disjoint_left, mem_partInd]
      exact ⟨fun h _ hwI hwN ↦ h ⟨hwI, hsub v hv hwN⟩ hwN,
        fun h _ ⟨hwI, _⟩ hwN ↦ h hwI hwN⟩
    rw [← hg_comp]
    exact condEntropyRV2_le_comp_right Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete
  have hsum_q : ∑ v ∈ EF, condEntropyRV2 (indV G v) (noNeighborInd G v) P =
      ∑ v ∈ EF, noNeighborProb G v :=
    Finset.sum_congr rfl fun v _ ↦ condEntropyRV2_indV_noNeighborInd G v
  linarith [hId, hchain, hcond_eq, hsubadd, Finset.sum_le_sum hdp, hsum_q]

/-- **Second Entropy Chain** (`main.tex:198-201`):
$H_2(I \cap \mathcal{O}) \le \frac{1}{d} \sum_{v \in \mathcal{E}}
\big(H_2(q(v)) + (1 - q(v))\log_2(2^d - 1)\big)$. -/
theorem kahn_entropy_chain_two [Fintype V] {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ}
    (hd : 0 < d) (hreg : G.IsRegularOfDegree d) {EF OF : Finset V}
    (hbip : G.IsBipartiteWith (EF : Set V) (OF : Set V)) :
    shannonEntropyRV2 (partInd G OF) (indepUniformMeasure G) ≤
      (1 / (d : ℝ)) * ∑ v ∈ EF,
        (InformationTheory.binEntropy2 (noNeighborProb G v) +
          (1 - noNeighborProb G v) * Real.logb 2 ((2 : ℝ) ^ d - 1)) := by
  classical
  let P := indepUniformMeasure G
  let p := indepUniformPMF G
  have := isProbabilityMeasure_indepUniformMeasure G
  obtain ⟨_, _, hsub, hcov_O, _⟩ := bipartite_regular_finset_parts hd hreg hbip
  let vecO : ↥G.indepFinsets → (↥OF → Bool) := fun I u ↦ indV G u.1 I
  let toOF : (↥OF → Bool) → Finset V :=
    fun f ↦ (Finset.univ.filter fun u : ↥OF ↦ f u = true).image Subtype.val
  have htoOF_inj : Function.Injective toOF := fun f₁ f₂ heq ↦ funext fun ⟨u, hu⟩ ↦ by
    have hmem : u ∈ toOF f₁ ↔ u ∈ toOF f₂ := by rw [heq]
    simp only [toOF, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Subtype.exists, exists_and_right, exists_eq_right, hu, exists_true_left] at hmem
    cases hf1 : f₁ ⟨u, hu⟩ <;> cases hf2 : f₂ ⟨u, hu⟩ <;> simp_all
  have hvecO_comp : toOF ∘ vecO = partInd G OF := funext fun I ↦ Finset.ext fun u ↦ by
    simp [toOF, vecO, and_comm]
  have hp_map : P.map vecO = (p.map vecO).toMeasure := by
    rw [show P = p.toMeasure from indepUniformMeasure_def G,
      ← PMF.toMeasure_map vecO p Measurable.of_discrete]
  have hO_eq : shannonEntropyRV2 (partInd G OF) P = shannonEntropy2 (p.map vecO).toMeasure := by
    rw [← hvecO_comp, shannonEntropyRV2_comp_of_injective Measurable.of_discrete.aemeasurable
      htoOF_inj Measurable.of_discrete, shannonEntropyRV2_def,
      InformationTheory.shannonEntropyRVReal_def, hp_map, shannonEntropy2_def]
  let S : V → Finset ↥OF := fun v ↦ Finset.univ.filter fun u : ↥OF ↦ u.1 ∈ G.neighborFinset v
  have hcov : ∀ u : ↥OF, d ≤ (EF.filter fun v ↦ u ∈ S v).card := fun u ↦ by
    have heq : EF.filter (fun v ↦ u ∈ S v) = EF.filter (fun v ↦ u.1 ∈ G.neighborFinset v) := by
      ext v; simp [S]
    rw [heq]; exact (hcov_O u.1 u.2).ge
  have hsh := shearer_lemma_bits (p.map vecO).toMeasure EF S hd hcov
  have hsub_eq : ∀ v ∈ EF,
      subsetEntropy2 (p.map vecO).toMeasure (S v) =
        shannonEntropyRV2 (partInd G (G.neighborFinset v)) P := fun v hv ↦ by
    rw [subsetEntropy2_def, InformationTheory.subsetEntropyReal_eq_shannonEntropyReal, ← hp_map,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    let toNv : (∀ u : ↥(S v), Bool) → Finset V :=
      fun f ↦ (Finset.univ.filter fun u : ↥(S v) ↦ f u = true).image fun u ↦ u.1.1
    have htoNv_inj : Function.Injective toNv := fun f₁ f₂ heq ↦ funext fun u ↦ by
      have hmem : u.1.1 ∈ toNv f₁ ↔ u.1.1 ∈ toNv f₂ := by rw [heq]
      have hiff : ∀ f : ↥(S v) → Bool, u.1.1 ∈ toNv f ↔ f u = true := fun f ↦ by
        simp only [toNv, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨u', hu', h⟩ ↦ by
            have : u' = u := Subtype.ext (Subtype.ext h)
            subst this; exact hu',
          fun h ↦ ⟨u, h, rfl⟩⟩
      rw [hiff, hiff] at hmem
      cases hf1 : f₁ u <;> cases hf2 : f₂ u <;> simp_all
    have hcomp : toNv ∘ ((S v).restrict ∘ vecO) = partInd G (G.neighborFinset v) := by
      funext I; ext w
      simp only [Function.comp_apply, toNv, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, mem_partInd]
      constructor
      · rintro ⟨⟨⟨u, huO⟩, huS⟩, hI, rfl⟩
        dsimp only [Finset.restrict, vecO] at hI
        dsimp only [S] at huS
        exact ⟨(indV_eq_true_iff G u I).mp hI, (Finset.mem_filter.mp huS).2⟩
      · rintro ⟨hwI, hwN⟩
        exact ⟨⟨⟨w, hsub v hv hwN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwN⟩⟩,
          (indV_eq_true_iff G w I).mpr hwI, rfl⟩
    have hrv : shannonEntropyRV2 ((S v).restrict ∘ vecO) P =
        shannonEntropyRV2 (partInd G (G.neighborFinset v)) P := by
      rw [← hcomp]
      exact (shannonEntropyRV2_comp_of_injective Measurable.of_discrete.aemeasurable
        htoNv_inj Measurable.of_discrete).symm
    rw [← hrv, shannonEntropyRV2_def, InformationTheory.shannonEntropyRVReal_def]
  have hXv_le : ∀ v ∈ EF,
      shannonEntropyRV2 (partInd G (G.neighborFinset v)) P ≤
        InformationTheory.binEntropy2 (noNeighborProb G v) +
          (1 - noNeighborProb G v) * Real.logb 2 ((2 : ℝ) ^ d - 1) := fun v _ ↦ by
    let Xv := partInd G (G.neighborFinset v)
    let Qv := noNeighborInd G v
    have hchain := shannonEntropyRV2_prod_eq_right (U := Xv) (V := Qv) (P := P)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    let f : Finset V → Bool := fun A ↦ decide (A = ∅)
    have hf_comp : f ∘ Xv = Qv := funext fun I ↦ by
      simp only [Function.comp_apply, f, Xv, Qv]
      rw [Bool.eq_iff_iff, decide_eq_true_eq, partInd_eq_empty_iff, noNeighborInd_eq_true_iff]
    have hdet : shannonEntropyRV2 (fun I ↦ (Xv I, Qv I)) P = shannonEntropyRV2 Xv P := by
      rw [show (fun I ↦ (Xv I, Qv I)) = (fun A ↦ (A, f A)) ∘ Xv by funext I; simp [← hf_comp]]
      exact shannonEntropyRV2_comp_of_injective Measurable.of_discrete.aemeasurable
        (fun _ _ h ↦ congrArg Prod.fst h) Measurable.of_discrete
    linarith [hchain, hdet, shannonEntropyRV2_noNeighborInd G v,
      condEntropyRV2_neighborInd_le (hreg v)]
  rw [hO_eq]
  refine hsh.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v hv ↦ ?_) (by positivity))
  rw [hsub_eq v hv]
  exact hXv_le v hv

/-- Logarithmic form of Kahn's theorem (`main.tex:138, 207-210`):
$\log_2 i(G) \le \frac{|V|}{2d} \log_2(2^{d+1} - 1)$. -/
theorem kahn_bipartite_regular_log2_le [Fintype V] {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ}
    (hd : 0 < d) (hreg : G.IsRegularOfDegree d) (hbip : G.IsBipartite) :
    Real.logb 2 (G.merrifieldSimmonsIndex : ℝ) ≤
      ((Fintype.card V : ℝ) / (2 * (d : ℝ))) * Real.logb 2 ((2 : ℝ) ^ (d + 1) - 1) := by
  classical
  obtain ⟨E, O, hEO⟩ := hbip.exists_isBipartiteWith
  let EF := Finset.univ.filter (· ∈ E)
  let OF := Finset.univ.filter (· ∈ O)
  have hEO' : G.IsBipartiteWith (EF : Set V) (OF : Set V) := by
    simpa [EF, OF] using hEO
  obtain ⟨_, _, _, _, hcard_EF⟩ := bipartite_regular_finset_parts hd hreg hEO'
  have hc1 := kahn_entropy_chain_one hd hreg hEO'
  have hc2 := kahn_entropy_chain_two hd hreg hEO'
  rw [shannonEntropyRV2_id_indepUniformMeasure] at hc1
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h2d_ge : (2 : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast Nat.le_self_pow hd.ne' 2
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by linarith
  have hB_pos : (0 : ℝ) < (2 : ℝ) ^ d - 1 := by linarith
  have hq_sum : ∑ v ∈ EF, noNeighborProb G v =
      (1 / (d : ℝ)) * ∑ v ∈ EF, (d : ℝ) * noNeighborProb G v := by
    rw [← Finset.mul_sum]; field_simp [hd_pos.ne']
  have hd_log : (d : ℝ) = Real.logb 2 ((2 : ℝ) ^ d) := by
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  have hterm : ∀ v ∈ EF,
      (InformationTheory.binEntropy2 (noNeighborProb G v) +
        (1 - noNeighborProb G v) * Real.logb 2 ((2 : ℝ) ^ d - 1)) +
        (d : ℝ) * noNeighborProb G v ≤ Real.logb 2 ((2 : ℝ) ^ (d + 1) - 1) := fun v _ ↦ by
    have hcalc := binEntropy2_add_mul_log2_le hd
      (noNeighborProb_nonneg G v) (noNeighborProb_le_one G v)
    rw [Real.logb_div h2d_pos.ne' hB_pos.ne', ← hd_log] at hcalc
    linarith
  have hsum_le : ∑ v ∈ EF, ((InformationTheory.binEntropy2 (noNeighborProb G v) +
        (1 - noNeighborProb G v) * Real.logb 2 ((2 : ℝ) ^ d - 1)) +
        (d : ℝ) * noNeighborProb G v) ≤
      (EF.card : ℝ) * Real.logb 2 ((2 : ℝ) ^ (d + 1) - 1) :=
    (Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  have hcard_real : (EF.card : ℝ) = (Fintype.card V : ℝ) / 2 := by
    have hcast : (2 : ℝ) * (EF.card : ℝ) = (Fintype.card V : ℝ) := by exact_mod_cast hcard_EF
    linarith
  calc Real.logb 2 (G.merrifieldSimmonsIndex : ℝ)
      ≤ (1 / (d : ℝ)) * ∑ v ∈ EF, (InformationTheory.binEntropy2 (noNeighborProb G v) +
          (1 - noNeighborProb G v) * Real.logb 2 ((2 : ℝ) ^ d - 1)) +
          ∑ v ∈ EF, noNeighborProb G v := by linarith
    _ = (1 / (d : ℝ)) * ∑ v ∈ EF, ((InformationTheory.binEntropy2 (noNeighborProb G v) +
          (1 - noNeighborProb G v) * Real.logb 2 ((2 : ℝ) ^ d - 1)) +
          (d : ℝ) * noNeighborProb G v) := by
        rw [hq_sum, ← mul_add, ← Finset.sum_add_distrib]
    _ ≤ (1 / (d : ℝ)) * ((EF.card : ℝ) * Real.logb 2 ((2 : ℝ) ^ (d + 1) - 1)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = ((Fintype.card V : ℝ) / (2 * (d : ℝ))) * Real.logb 2 ((2 : ℝ) ^ (d + 1) - 1) := by
        rw [hcard_real]; ring

/-- **Kahn's Theorem** (`thm:Kahn`, `main.tex:129-134`): for every finite `d`-regular (`0 < d`)
bipartite graph `G` on `N = Fintype.card V` vertices,
`i(G) ≤ (2 ^ (d + 1) - 1) ^ (N / (2 * d))`. -/
theorem kahn_bipartite_regular_le [Fintype V] {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ}
    (hd : 0 < d) (hreg : G.IsRegularOfDegree d) (hbip : G.IsBipartite) :
    (G.merrifieldSimmonsIndex : ℝ) ≤
      ((2 : ℝ) ^ (d + 1) - 1) ^ ((Fintype.card V : ℝ) / (2 * (d : ℝ))) := by
  have hlog := kahn_bipartite_regular_log2_le hd hreg hbip
  have h2d1_pos : (0 : ℝ) < (2 : ℝ) ^ (d + 1) - 1 := by
    have : (2 : ℝ) ≤ (2 : ℝ) ^ (d + 1) := by exact_mod_cast Nat.le_self_pow (Nat.succ_ne_zero d) 2
    linarith
  have hi_pos : (0 : ℝ) < (G.merrifieldSimmonsIndex : ℝ) := by
    exact_mod_cast G.one_le_merrifieldSimmonsIndex
  rw [← Real.logb_rpow_eq_mul_logb_of_pos h2d1_pos] at hlog
  exact (Real.logb_le_logb one_lt_two hi_pos (Real.rpow_pos_of_pos h2d1_pos _)).mp hlog

/-- **Kahn's Theorem (Unconditional Power-Cleared `ℕ` Form)**: for every finite `d`-regular
bipartite graph `G` (for all `d : ℕ`), `i(G) ^ (2 * d) ≤ (2 ^ (d + 1) - 1) ^ |V|`. -/
theorem kahn_bipartite_regular_pow_le [Fintype V] {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hbip : G.IsBipartite) :
    G.merrifieldSimmonsIndex ^ (2 * d) ≤ (2 ^ (d + 1) - 1) ^ Fintype.card V := by
  rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hd
  · norm_num
  · have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _)
      (kahn_bipartite_regular_le hd hreg hbip) (2 * d)
    have hbase_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (d + 1) - 1 := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (d + 1) := one_le_pow₀ (by norm_num); linarith
    have hrhs : (((2 : ℝ) ^ (d + 1) - 1) ^ ((Fintype.card V : ℝ) / (2 * (d : ℝ)))) ^ (2 * d) =
        ((2 : ℝ) ^ (d + 1) - 1) ^ Fintype.card V := by
      rw [← Real.rpow_natCast _ (2 * d), ← Real.rpow_mul hbase_nn,
        ← Real.rpow_natCast _ (Fintype.card V)]
      congr 1
      have hc : ((2 * d : ℕ) : ℝ) = 2 * (d : ℝ) := by push_cast; ring
      rw [hc, div_mul_cancel₀ _ (by positivity)]
    rw [hrhs] at hpow
    have hsub : ((2 ^ (d + 1) - 1 : ℕ) : ℝ) = (2 : ℝ) ^ (d + 1) - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide)), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [← hsub] at hpow
    exact_mod_cast hpow

/-- Equality in Kahn's theorem (`main.tex:133`): whenever `G` is a disjoint union of copies of
$K_{d,d}$ (`0 < d`), $i(G) = (2^{d+1} - 1)^{|V|/(2d)}$. -/
theorem kahn_bipartite_regular_eq_of_isDisjointUnionOfKdd [Fintype V] {G : SimpleGraph V}
    {d : ℕ} (hd : 0 < d) (hG : IsDisjointUnionOfKdd G d) :
    (G.merrifieldSimmonsIndex : ℝ) =
      ((2 : ℝ) ^ (d + 1) - 1) ^ ((Fintype.card V : ℝ) / (2 * (d : ℝ))) := by
  classical
  let t : ℕ := Fintype.card G.ConnectedComponent
  let eComp : G.ConnectedComponent ≃ Fin t := Fintype.equivFin G.ConnectedComponent
  let φ : ∀ C : G.ConnectedComponent,
      C.toSimpleGraph ≃g completeBipartiteGraph (Fin d) (Fin d) :=
    fun C ↦ Classical.choice (isDisjointUnionOfKdd_iff.mp hG C)
  have hleft : ∀ (v : V) (C : G.ConnectedComponent) (hC : C = G.connectedComponentMk v)
      (hx : v ∈ C.supp),
      ((φ C).symm ((φ (G.connectedComponentMk v))
        ⟨v, (ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩)).1 = v := by
    rintro v _ rfl _; exact congrArg Subtype.val ((φ _).left_inv _)
  have hright : ∀ (k : Fin t) (w : Fin d ⊕ Fin d) (C : G.ConnectedComponent)
      (hC : G.connectedComponentMk ((φ (eComp.symm k)).symm w).1 = C)
      (hx : ((φ (eComp.symm k)).symm w).1 ∈ C.supp),
      φ C ⟨((φ (eComp.symm k)).symm w).1, hx⟩ = w := by
    intro k w C hC hx
    have hC' : C = eComp.symm k :=
      hC.symm.trans ((ConnectedComponent.mem_supp_iff _ _).mp ((φ (eComp.symm k)).symm w).2)
    subst hC'; exact (φ (eComp.symm k)).apply_symm_apply w
  let e : V ≃ Fin t × (Fin d ⊕ Fin d) :=
    { toFun := fun v ↦ (eComp (G.connectedComponentMk v),
        φ (G.connectedComponentMk v) ⟨v, (ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩)
      invFun := fun ⟨k, w⟩ ↦ ((φ (eComp.symm k)).symm w).1
      left_inv := fun v ↦ hleft v _ (eComp.symm_apply_apply _)
        ((ConnectedComponent.mem_supp_iff _ _).mpr (eComp.symm_apply_apply _).symm)
      right_inv := fun ⟨k, w⟩ ↦ Prod.ext
        (by dsimp only
            rw [(ConnectedComponent.mem_supp_iff _ _).mp ((φ (eComp.symm k)).symm w).2]
            exact eComp.apply_symm_apply k)
        (hright k w _ rfl ((ConnectedComponent.mem_supp_iff _ _).mpr rfl)) }
  let iso : G ≃g ((⊥ : SimpleGraph (Fin t)) □ completeBipartiteGraph (Fin d) (Fin d)) :=
    { toEquiv := e
      map_rel_iff' := by
        intro u v
        dsimp only [e]
        rw [bot_boxProd_adj]
        have hmp : ∀ (C₁ C₂ : G.ConnectedComponent) (h : C₁ = C₂)
            (hu : u ∈ C₁.supp) (hv : v ∈ C₂.supp),
            (completeBipartiteGraph (Fin d) (Fin d)).Adj (φ C₁ ⟨u, hu⟩) (φ C₂ ⟨v, hv⟩) →
            G.Adj u v := by
          rintro C _ rfl hu hv hadj; exact (φ C).map_adj_iff.mp hadj
        have hmpr : ∀ (C₁ C₂ : G.ConnectedComponent) (h : C₁ = C₂)
            (hu : u ∈ C₁.supp) (hv : v ∈ C₂.supp),
            G.Adj u v →
            (completeBipartiteGraph (Fin d) (Fin d)).Adj (φ C₁ ⟨u, hu⟩) (φ C₂ ⟨v, hv⟩) := by
          rintro C _ rfl hu hv hadj; exact (φ C).map_adj_iff.mpr hadj
        constructor
        · rintro ⟨hk, hadj⟩
          exact hmp (G.connectedComponentMk u) (G.connectedComponentMk v) (eComp.injective hk)
            ((ConnectedComponent.mem_supp_iff _ _).mpr rfl)
            ((ConnectedComponent.mem_supp_iff _ _).mpr rfl) hadj
        · intro hadj
          have hC : G.connectedComponentMk u = G.connectedComponentMk v :=
            ConnectedComponent.eq.mpr hadj.reachable
          exact ⟨congrArg eComp hC,
            hmpr (G.connectedComponentMk u) (G.connectedComponentMk v) hC
              ((ConnectedComponent.mem_supp_iff _ _).mpr rfl)
              ((ConnectedComponent.mem_supp_iff _ _).mpr rfl) hadj⟩ }
  rw [iso.merrifieldSimmonsIndex_eq, Fintype.card_congr iso.toEquiv]
  exact merrifieldSimmonsIndex_bot_boxProd_completeBipartiteGraph_eq_rpow hd t

end KahnMainProof

end Papers.arxiv_2405_18815
