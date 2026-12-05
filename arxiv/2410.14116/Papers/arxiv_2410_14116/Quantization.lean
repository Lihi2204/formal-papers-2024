module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen Zhou, Yanglei Song, Serdar Yüksel,
   "Robustness to Model Approximation, Model Learning From Data, and Sample Complexity in
   Wasserstein Regular MDPs", arXiv:2410.14116 (v1), https://arxiv.org/abs/2410.14116v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14116.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Kernel.Composition.CompMap
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Kernel.Moment

/-!
# State-Space Quantization, Piecewise-Constant Extensions, and Minorization Discretization

State-space quantization schemes, quantized finite-state Markov decision processes, piecewise
constant extensions I and II, uniform and Wasserstein-1 approximation bounds, minorization
discretization, and value-function / optimality-equation lifting between finite and extended MDPs.

## Main declarations

- `Papers.arxiv_2410_14116.StatePartition`,
  `Papers.arxiv_2410_14116.StatePartition.binIndex`,
  `Papers.arxiv_2410_14116.StatePartition.quantizer`,
  `Papers.arxiv_2410_14116.StatePartition.quantizationError`:
  finite measurable partitions $\{B_i\}_{i=1}^M$ with bin representatives $y_i \in B_i$, measurable
  bin-index and quantizer maps, and partition diameter $\delta_M$.
- `Papers.arxiv_2410_14116.binCondMeasure`,
  `Papers.arxiv_2410_14116.quantizedCost`,
  `Papers.arxiv_2410_14116.quantizedKernel`:
  conditional bin probability measures $\hat{\pi}_i$, quantized finite-state cost $c^{\pi, M}$,
  and quantized finite-state transition kernel $\mathcal{T}^{\pi, M}$.
- `Papers.arxiv_2410_14116.extICost`,
  `Papers.arxiv_2410_14116.extIKernel`,
  `Papers.arxiv_2410_14116.extIPolicy`,
  `Papers.arxiv_2410_14116.supNorm_sub_extICost_le`,
  `Papers.arxiv_2410_14116.kernelWassersteinEDist_extIKernel_le`,
  `Papers.arxiv_2410_14116.Minorization.extIKernel`:
  piecewise constant extension I $(\overline{c^{\pi, M}}, \overline{\mathcal{T}^{\pi, M}},
  \overline{\gamma})$, approximation error bounds in supremum norm and $d_{W_1}$, and preservation
  of minorization.
- `Papers.arxiv_2410_14116.extIIKernel`,
  `Papers.arxiv_2410_14116.kernelFunDist_extIIKernel_eq`,
  `Papers.arxiv_2410_14116.supNorm_extICost_sub_eq`,
  `Papers.arxiv_2410_14116.wassersteinEDist_extIKernel_extIIKernel_le`,
  `Papers.arxiv_2410_14116.kernelWassersteinEDist_extIIKernel_quantized_le`:
  piecewise constant extension II $\widetilde{\mathcal{S}}$, exact isometric preservation of $d_f$
  and supremum cost error, and $(1 + L_{\mathcal{T}}) \delta_M$ bound in $d_{W_1}$.
- `Papers.arxiv_2410_14116.quantizedMinorant`,
  `Papers.arxiv_2410_14116.Minorization.extIIKernel_quantizedKernel`,
  `Papers.arxiv_2410_14116.wassersteinEDist_quantizedMinorant_le`,
  `Papers.arxiv_2410_14116.lemma_minorization_for_discretization`:
  discretized minorant probability measure $\tau^M = \rho \circ q^{-1}$, minorization of
  $\widetilde{\mathcal{T}^{\pi, M}}$ by $(\tau^M, \varepsilon)$, and $W_1(\rho, \tau^M) \le
  \delta_M$.
- `Papers.arxiv_2410_14116.discountedValue_extIIKernel_eq`,
  `Papers.arxiv_2410_14116.discountedValue_extIKernel_eq`,
  `Papers.arxiv_2410_14116.averageValue_extIIKernel_eq`,
  `Papers.arxiv_2410_14116.averageValue_extIKernel_eq`,
  `Papers.arxiv_2410_14116.dcoe_extIIKernel_of_fin`,
  `Papers.arxiv_2410_14116.dcoe_extIKernel_of_fin`,
  `Papers.arxiv_2410_14116.acoe_extIIKernel_of_fin`,
  `Papers.arxiv_2410_14116.acoe_extIKernel_of_fin`:
  exact correspondence of one-step operators, stationary value functions, and DCOE / ACOE Bellman
  equations between finite-state MDPs and their piecewise-constant extensions I and II.

## Source correspondence

Corresponds to `ZSYModelApproximation.tex` (`arXiv:2410.14116v1`):
- Section 3.1:
  - `\label{finitemodeldef}`: `StatePartition`, `binCondMeasure`, `quantizedCost`,
    `quantizedKernel`.
  - `\label{def:piece-wise-extension-I}`: `extICost`, `extIKernel`, `extIPolicy`.
  - `\label{diameter_def}`: `StatePartition.quantizationError`.
  - `\label{piecewiseconstantextensionerror}`: `supNorm_sub_extICost_le`,
    `kernelWassersteinEDist_extIKernel_le`, `lemma_piecewise_constant_extension_error`.
  - `\label{def:piece-wise-extension-II-kernel}`: `extIIKernel`.
  - `\label{anotherextension_error}`: `kernelWassersteinEDist_extIIKernel_quantized_le`.
- Section 3.2.1:
  - `\label{lemma:minorization_for_discretization}`: `quantizedMinorant`,
    `Minorization.extIIKernel_quantizedKernel`, `wassersteinEDist_quantizedMinorant_le`,
    `lemma_minorization_for_discretization`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2410_14116

/-! ### 1. Finite Measurable State Partitions and Quantizers -/

/-- A finite measurable `M`-partition `{B_i}_{i=1}^M` of a measurable state space `X` together with
a representative point `y_i ∈ B_i` in each bin. -/
@[ext]
structure StatePartition (X : Type*) [MeasurableSpace X] (M : ℕ) where
  /-- The `M` partition cells `B_i ⊆ X`. -/
  bins : Fin M → Set X
  /-- Representative point `y_i` chosen inside bin `B_i`. -/
  reps : Fin M → X
  /-- Every bin `B_i` is measurable. -/
  bins_measurable : ∀ i, MeasurableSet (bins i)
  /-- Distinct bins are pairwise disjoint. -/
  bins_disjoint : Pairwise (Disjoint on bins)
  /-- The union of all bins covers `X`. -/
  bins_cover : (⋃ i : Fin M, bins i) = Set.univ
  /-- Each representative `y_i` belongs to its bin `B_i`. -/
  reps_mem : ∀ i, reps i ∈ bins i

namespace StatePartition

section Measurable

variable {X : Type*} [MeasurableSpace X] {M : ℕ}

/-- Every state `x : X` belongs to at least one bin of `P`. -/
theorem exists_mem_bins (P : StatePartition X M) (x : X) : ∃ i : Fin M, x ∈ P.bins i :=
  mem_iUnion.1 (P.bins_cover ▸ mem_univ x)

/-- If `X` is nonempty, the number of bins `M` is strictly positive. -/
theorem pos_of_nonempty [Nonempty X] (P : StatePartition X M) : 0 < M :=
  let ⟨x⟩ := ‹Nonempty X›; (P.exists_mem_bins x).choose.pos

/-- If `x ∈ P.bins i` and `x ∈ P.bins j`, then `i = j`. -/
theorem eq_of_mem_bins (P : StatePartition X M) {i j : Fin M} {x : X}
    (hi : x ∈ P.bins i) (hj : x ∈ P.bins j) : i = j := by
  by_contra hne; exact Set.disjoint_left.1 (P.bins_disjoint hne) hi hj

/-- The unique bin index `i : Fin M` such that `x ∈ P.bins i`. -/
noncomputable def binIndex (P : StatePartition X M) (x : X) : Fin M := (P.exists_mem_bins x).choose

@[simp] theorem mem_bins_binIndex (P : StatePartition X M) (x : X) : x ∈ P.bins (P.binIndex x) :=
  (P.exists_mem_bins x).choose_spec

@[simp] theorem binIndex_eq_iff (P : StatePartition X M) {x : X} {i : Fin M} :
    P.binIndex x = i ↔ x ∈ P.bins i :=
  ⟨fun h ↦ h ▸ P.mem_bins_binIndex x, fun h ↦ P.eq_of_mem_bins (P.mem_bins_binIndex x) h⟩

/-- If `x ∈ P.bins i`, then `P.binIndex x = i`. -/
theorem binIndex_of_mem (P : StatePartition X M) {x : X} {i : Fin M} (hx : x ∈ P.bins i) :
    P.binIndex x = i := P.binIndex_eq_iff.2 hx

@[simp] theorem binIndex_reps (P : StatePartition X M) (i : Fin M) : P.binIndex (P.reps i) = i :=
  P.binIndex_of_mem (P.reps_mem i)

/-- `P.binIndex` is surjective (`P.reps` is a right inverse). -/
theorem surjective_binIndex (P : StatePartition X M) : Surjective P.binIndex :=
  fun i ↦ ⟨P.reps i, P.binIndex_reps i⟩

@[simp] theorem preimage_binIndex_singleton (P : StatePartition X M) (i : Fin M) :
    P.binIndex ⁻¹' {i} = P.bins i := by ext x; simp

/-- Preimage of any set `s ⊆ Fin M` under `P.binIndex` as a union of bins. -/
theorem preimage_binIndex (P : StatePartition X M) (s : Set (Fin M)) :
    P.binIndex ⁻¹' s = ⋃ i : Fin M, ⋃ (_ : i ∈ s), P.bins i := by
  ext x; simp only [mem_preimage, mem_iUnion, exists_prop]
  exact ⟨fun hx ↦ ⟨P.binIndex x, hx, P.mem_bins_binIndex x⟩,
    fun ⟨i, his, hxi⟩ ↦ P.binIndex_of_mem hxi ▸ his⟩

/-- `P.binIndex : X → Fin M` is measurable. -/
theorem measurable_binIndex (P : StatePartition X M) : Measurable P.binIndex := fun s _ ↦ by
  rw [P.preimage_binIndex s]
  exact MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦ P.bins_measurable i

/-- The state quantizer `q : X → X` mapping `x ∈ B_i` to its bin representative `y_i`. -/
noncomputable def quantizer (P : StatePartition X M) (x : X) : X := P.reps (P.binIndex x)

/-- Definitional unfolding of `quantizer`. -/
theorem quantizer_def (P : StatePartition X M) : P.quantizer = fun x ↦ P.reps (P.binIndex x) := by
  funext x; rw [quantizer]

@[simp] theorem quantizer_apply (P : StatePartition X M) (x : X) :
    P.quantizer x = P.reps (P.binIndex x) := by rw [quantizer]

/-- For `x ∈ P.bins i`, `P.quantizer x = P.reps i`. -/
theorem quantizer_of_mem (P : StatePartition X M) {x : X} {i : Fin M} (hx : x ∈ P.bins i) :
    P.quantizer x = P.reps i := by rw [quantizer_apply, P.binIndex_of_mem hx]

/-- `P.quantizer` fixes each bin representative `P.reps i`. -/
theorem quantizer_reps (P : StatePartition X M) (i : Fin M) :
    P.quantizer (P.reps i) = P.reps i := by rw [quantizer_apply, P.binIndex_reps]

/-- Every quantized state `P.quantizer x` lies in the same bin `P.bins (P.binIndex x)` as `x`. -/
theorem quantizer_mem_bins (P : StatePartition X M) (x : X) :
    P.quantizer x ∈ P.bins (P.binIndex x) := P.reps_mem (P.binIndex x)

/-- Quantizing `x` preserves its bin index. -/
theorem binIndex_quantizer (P : StatePartition X M) (x : X) :
    P.binIndex (P.quantizer x) = P.binIndex x := P.binIndex_reps (P.binIndex x)

/-- `P.quantizer` is idempotent. -/
theorem quantizer_quantizer (P : StatePartition X M) (x : X) :
    P.quantizer (P.quantizer x) = P.quantizer x := P.quantizer_reps (P.binIndex x)

/-- `P.quantizer : X → X` is measurable. -/
theorem measurable_quantizer (P : StatePartition X M) : Measurable P.quantizer := by
  rw [quantizer_def]; exact (measurable_of_finite P.reps).comp P.measurable_binIndex

end Measurable

section Metric
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {M : ℕ}

/-- Quantization error `δ_M = sSup (Set.range fun i : Fin M ↦ Metric.diam (P.bins i))`. -/
noncomputable def quantizationError (P : StatePartition X M) : ℝ :=
  sSup (Set.range fun i : Fin M ↦ Metric.diam (P.bins i))

/-- Definitional unfolding of `quantizationError`. -/
theorem quantizationError_def (P : StatePartition X M) :
    P.quantizationError = sSup (Set.range fun i : Fin M ↦ Metric.diam (P.bins i)) := by
  rw [quantizationError]

/-- `P.quantizationError` is always nonnegative. -/
theorem quantizationError_nonneg (P : StatePartition X M) : 0 ≤ P.quantizationError := by
  rw [quantizationError_def]; exact Real.sSup_nonneg fun _ ⟨_, hi⟩ ↦ hi ▸ Metric.diam_nonneg

/-- For every bin `i : Fin M`, `Metric.diam (P.bins i) ≤ P.quantizationError`. -/
theorem diam_bins_le_quantizationError (P : StatePartition X M) (i : Fin M) :
    Metric.diam (P.bins i) ≤ P.quantizationError := by
  rw [quantizationError_def]; exact le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩

/-- When `0 < M`, `P.quantizationError` equals the finite maximum over `Finset.univ`. -/
theorem quantizationError_eq_sup' (P : StatePartition X M) (hM : 0 < M) :
    P.quantizationError =
      (Finset.univ : Finset (Fin M)).sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ (Metric.diam ∘ P.bins) := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun i _ ↦ P.diam_bins_le_quantizationError i)
  rw [quantizationError_def]; refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨i, rfl⟩; exact Finset.le_sup' (Metric.diam ∘ P.bins) (Finset.mem_univ i)

/-- Two points in the same bounded bin `P.bins i` lie within distance `P.quantizationError`. -/
theorem dist_le_quantizationError_of_mem (P : StatePartition X M)
    (hbdd : ∀ i, Bornology.IsBounded (P.bins i)) {i : Fin M} {x y : X}
    (hx : x ∈ P.bins i) (hy : y ∈ P.bins i) : dist x y ≤ P.quantizationError :=
  (Metric.dist_le_diam_of_mem (hbdd i) hx hy).trans (P.diam_bins_le_quantizationError i)

/-- Extended distance version of `dist_le_quantizationError_of_mem`. -/
theorem edist_le_ofReal_quantizationError_of_mem (P : StatePartition X M)
    (hbdd : ∀ i, Bornology.IsBounded (P.bins i)) {i : Fin M} {x y : X}
    (hx : x ∈ P.bins i) (hy : y ∈ P.bins i) : edist x y ≤ ENNReal.ofReal P.quantizationError :=
  edist_dist x y ▸ ENNReal.ofReal_le_ofReal (P.dist_le_quantizationError_of_mem hbdd hx hy)

/-- Uniform displacement bound `dist x (P.quantizer x) ≤ P.quantizationError` for bounded bins. -/
theorem dist_quantizer_le (P : StatePartition X M) (hbdd : ∀ i, Bornology.IsBounded (P.bins i))
    (x : X) : dist x (P.quantizer x) ≤ P.quantizationError :=
  P.dist_le_quantizationError_of_mem hbdd (P.mem_bins_binIndex x) (P.quantizer_mem_bins x)

/-- Extended distance displacement bound `edist x (P.quantizer x) ≤ ofReal P.quantizationError`. -/
theorem edist_quantizer_le (P : StatePartition X M) (hbdd : ∀ i, Bornology.IsBounded (P.bins i))
    (x : X) : edist x (P.quantizer x) ≤ ENNReal.ofReal P.quantizationError :=
  edist_dist x _ ▸ ENNReal.ofReal_le_ofReal (P.dist_quantizer_le hbdd x)

/-- If all bins of `P` are bounded, the entire state space `X` is bounded. -/
theorem isBounded_univ_of_bins (P : StatePartition X M)
    (hbdd : ∀ i, Bornology.IsBounded (P.bins i)) : Bornology.IsBounded (Set.univ : Set X) :=
  P.bins_cover ▸ Bornology.isBounded_iUnion.2 hbdd

end Metric

end StatePartition

/-! ### 2. Conditional Bin Measures and Finite-State Quantized MDPs -/

section CondMeasure

variable {X : Type*} [MeasurableSpace X] {M : ℕ}

/-- Conditional weighting measure `π̂_i = π(B_i)⁻¹ • (π.restrict B_i)` on the `i`-th bin of `P`. -/
noncomputable def binCondMeasure (P : StatePartition X M) (π : Measure X) (i : Fin M) : Measure X :=
  (π (P.bins i))⁻¹ • π.restrict (P.bins i)

/-- Definitional unfolding of `binCondMeasure`. -/
theorem binCondMeasure_def (P : StatePartition X M) (π : Measure X) (i : Fin M) :
    binCondMeasure P π i = (π (P.bins i))⁻¹ • π.restrict (P.bins i) := by rw [binCondMeasure]

/-- Evaluation of `binCondMeasure P π i` on any set `A ⊆ X`. -/
theorem binCondMeasure_apply (P : StatePartition X M) (π : Measure X) (i : Fin M) (A : Set X) :
    binCondMeasure P π i A = (π (P.bins i))⁻¹ * π (A ∩ P.bins i) := by
  rw [binCondMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply' (P.bins_measurable i)]

/-- `binCondMeasure P π i` assigns zero mass to `(P.bins i)ᶜ`. -/
theorem binCondMeasure_compl_bins (P : StatePartition X M) (π : Measure X) (i : Fin M) :
    binCondMeasure P π i (P.bins i)ᶜ = 0 := by
  rw [binCondMeasure_apply, compl_inter_self, measure_empty, mul_zero]

/-- Almost every point under `binCondMeasure P π i` belongs to `P.bins i`. -/
theorem ae_mem_bins_binCondMeasure (P : StatePartition X M) (π : Measure X) (i : Fin M) :
    ∀ᵐ z ∂(binCondMeasure P π i), z ∈ P.bins i := by
  rw [ae_iff, show {z : X | ¬z ∈ P.bins i} = (P.bins i)ᶜ from rfl]
  exact binCondMeasure_compl_bins P π i

/-- When `0 < π (P.bins i)` and `π` is finite, `binCondMeasure P π i` is a probability measure. -/
theorem isProbabilityMeasure_binCondMeasure (P : StatePartition X M) {π : Measure X}
    [IsFiniteMeasure π] {i : Fin M} (hπi : 0 < π (P.bins i)) :
    IsProbabilityMeasure (binCondMeasure P π i) :=
  ⟨by rw [binCondMeasure_apply, univ_inter,
    ENNReal.inv_mul_cancel hπi.ne' (measure_ne_top π (P.bins i))]⟩

/-- Lebesgue integral against `binCondMeasure P π i`. -/
theorem lintegral_binCondMeasure (P : StatePartition X M) (π : Measure X) (i : Fin M)
    (f : X → ℝ≥0∞) :
    ∫⁻ z, f z ∂(binCondMeasure P π i) = (π (P.bins i))⁻¹ * ∫⁻ z in P.bins i, f z ∂π := by
  rw [binCondMeasure_def, lintegral_smul_measure, smul_eq_mul]

/-- Bochner integral against `binCondMeasure P π i`. -/
theorem integral_binCondMeasure (P : StatePartition X M) (π : Measure X) (i : Fin M) (f : X → ℝ) :
    ∫ z, f z ∂(binCondMeasure P π i) = (π.real (P.bins i))⁻¹ * ∫ z in P.bins i, f z ∂π := by
  rw [binCondMeasure_def, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, measureReal_def]

end CondMeasure

section QuantizedCostDef

variable {X U : Type*} [MeasurableSpace X] {M : ℕ}

/-- Finite-state quantized cost function
`c^{π, M}(i, u) = ∫ z, c(z, u) ∂(binCondMeasure P π i) = (∫_{B_i} c(z, u) dπ(z)) / π(B_i)`. -/
noncomputable def quantizedCost (P : StatePartition X M) (π : Measure X) (c : X × U → ℝ)
    (p : Fin M × U) : ℝ :=
  ∫ z, c (z, p.2) ∂(binCondMeasure P π p.1)

/-- Definitional unfolding of `quantizedCost`. -/
theorem quantizedCost_def (P : StatePartition X M) (π : Measure X) (c : X × U → ℝ) :
    quantizedCost P π c = fun p ↦ ∫ z, c (z, p.2) ∂(binCondMeasure P π p.1) := by
  funext p; rw [quantizedCost]

@[simp] theorem quantizedCost_apply (P : StatePartition X M) (π : Measure X) (c : X × U → ℝ)
    (i : Fin M) (u : U) : quantizedCost P π c (i, u) = ∫ z, c (z, u) ∂(binCondMeasure P π i) := by
  rw [quantizedCost_def]

/-- Exact quotient formula `c^{π, M}(i, u) = (∫_{B_i} c(z, u) dπ(z)) / π.real(B_i)`. -/
theorem quantizedCost_eq_div (P : StatePartition X M) (π : Measure X) (c : X × U → ℝ)
    (i : Fin M) (u : U) :
    quantizedCost P π c (i, u) = (∫ z in P.bins i, c (z, u) ∂π) / π.real (P.bins i) := by
  rw [quantizedCost_apply, integral_binCondMeasure, div_eq_inv_mul]

/-- Nonnegativity of `quantizedCost` when `c` is nonnegative. -/
theorem quantizedCost_nonneg (P : StatePartition X M) (π : Measure X) {c : X × U → ℝ}
    (hc : ∀ p, 0 ≤ c p) (p : Fin M × U) : 0 ≤ quantizedCost P π c p :=
  integral_nonneg fun z ↦ hc (z, p.2)

/-- Uniform bound preservation for `quantizedCost`. -/
theorem abs_quantizedCost_le (P : StatePartition X M) {π : Measure X} [IsFiniteMeasure π]
    (hπ : ∀ i, 0 < π (P.bins i)) {c : X × U → ℝ} {B : ℝ} (hB : 0 ≤ B) (hc : ∀ p, |c p| ≤ B)
    (p : Fin M × U) : |quantizedCost P π c p| ≤ B := by
  rcases p with ⟨i, u⟩
  have : IsProbabilityMeasure (binCondMeasure P π i) := isProbabilityMeasure_binCondMeasure P (hπ i)
  rw [quantizedCost_apply]
  by_cases hi : Integrable (fun z ↦ c (z, u)) (binCondMeasure P π i)
  · calc |∫ z, c (z, u) ∂(binCondMeasure P π i)|
        ≤ ∫ z, |c (z, u)| ∂(binCondMeasure P π i) := abs_integral_le_integral_abs
      _ ≤ ∫ _z, B ∂(binCondMeasure P π i) :=
          integral_mono hi.abs (integrable_const B) fun z ↦ hc (z, u)
      _ = B := by simp
  · rw [integral_undef hi, abs_zero]; exact hB

end QuantizedCostDef

section QuantizedKernel

variable {X U : Type*} [MeasurableSpace X] [MeasurableSpace U] {M : ℕ}

private noncomputable def binCondKernel (P : StatePartition X M) (π : Measure X) :
    Kernel (Fin M) X where
  toFun := binCondMeasure P π
  measurable' := measurable_of_finite _

private lemma binCondKernel_apply (P : StatePartition X M) (π : Measure X) (i : Fin M) :
    binCondKernel P π i = binCondMeasure P π i := by rw [binCondKernel]; rfl

private lemma isMarkovKernel_binCondKernel (P : StatePartition X M) {π : Measure X}
    [IsFiniteMeasure π] (hπ : ∀ i, 0 < π (P.bins i)) : IsMarkovKernel (binCondKernel P π) :=
  ⟨fun i ↦ by rw [binCondKernel_apply]; exact isProbabilityMeasure_binCondMeasure P (hπ i)⟩

private noncomputable def binCondLiftKernel (P : StatePartition X M) (π : Measure X) :
    Kernel (Fin M × U) (X × U) :=
  (binCondKernel P π).prodMkRight U ×ₖ Kernel.prodMkLeft (Fin M) (Kernel.id : Kernel U U)

private lemma binCondLiftKernel_apply (P : StatePartition X M) {π : Measure X} [IsFiniteMeasure π]
    (hπ : ∀ i, 0 < π (P.bins i)) (i : Fin M) (u : U) :
    binCondLiftKernel P π (i, u) = (binCondMeasure P π i).map (Prod.mk · u) := by
  have : IsMarkovKernel (binCondKernel P π) := isMarkovKernel_binCondKernel P hπ
  rw [binCondLiftKernel, Kernel.prod_apply, Kernel.prodMkRight_apply]; dsimp only
  rw [binCondKernel_apply, Kernel.prodMkLeft_apply, Kernel.id_apply]
  ext s hs
  rw [Measure.prod_apply hs, Measure.map_apply measurable_prodMk_right hs,
    ← lintegral_indicator_one (measurable_prodMk_right hs)]
  refine lintegral_congr fun z ↦ ?_
  rw [Measure.dirac_apply' u (measurable_prodMk_left hs)]; rfl

private lemma isMarkovKernel_binCondLiftKernel (P : StatePartition X M) {π : Measure X}
    [IsFiniteMeasure π] (hπ : ∀ i, 0 < π (P.bins i)) :
    IsMarkovKernel (binCondLiftKernel (U := U) P π) := by
  have : IsMarkovKernel (binCondKernel P π) := isMarkovKernel_binCondKernel P hπ
  rw [binCondLiftKernel]; infer_instance

/-- Measurability of `quantizedCost P π c` on `Fin M × U` when `c` is measurable and `π` is finite.
-/
theorem measurable_quantizedCost (P : StatePartition X M) (π : Measure X) [IsFiniteMeasure π]
    {c : X × U → ℝ} (hc : Measurable c) (hπ : ∀ i, 0 < π (P.bins i)) :
    Measurable (quantizedCost P π c) := by
  have hfun : quantizedCost P π c = fun p : Fin M × U ↦ ∫ q, c q ∂(binCondLiftKernel P π p) := by
    funext ⟨i, u⟩
    rw [quantizedCost_apply, binCondLiftKernel_apply P hπ i u,
      integral_map measurable_prodMk_right.aemeasurable hc.aestronglyMeasurable]
  rw [hfun]; exact (hc.stronglyMeasurable.integral_kernel (κ := binCondLiftKernel P π)).measurable

/-- Kernel on `Fin M × U` averaging `T : Kernel (X × U) X` over bin `i` under `binCondMeasure`. -/
noncomputable def binAvgKernel (P : StatePartition X M) (π : Measure X) (T : Kernel (X × U) X) :
    Kernel (Fin M × U) X := T ∘ₖ binCondLiftKernel P π

/-- `binAvgKernel P π T` is a Markov kernel when `T` is Markov and `π` assigns positive bin masses.
-/
theorem isMarkovKernel_binAvgKernel (P : StatePartition X M) {π : Measure X} [IsFiniteMeasure π]
    (T : Kernel (X × U) X) [IsMarkovKernel T] (hπ : ∀ i, 0 < π (P.bins i)) :
    IsMarkovKernel (binAvgKernel P π T) := by
  have : IsMarkovKernel (binCondLiftKernel (U := U) P π) := isMarkovKernel_binCondLiftKernel P hπ
  rw [binAvgKernel]; infer_instance

/-- Pointwise measure identity `binAvgKernel P π T (i, u) = (binCondMeasure P π i).bind (T (·, u))`.
-/
theorem binAvgKernel_apply (P : StatePartition X M) {π : Measure X} [IsFiniteMeasure π]
    (T : Kernel (X × U) X) (hπ : ∀ i, 0 < π (P.bins i)) (i : Fin M) (u : U) :
    binAvgKernel P π T (i, u) = (binCondMeasure P π i).bind (fun z ↦ T (z, u)) := by
  rw [binAvgKernel, Kernel.comp_apply, binCondLiftKernel_apply P hπ i u]; ext A hA
  have hmeas : Measurable fun z : X ↦ T (z, u) := T.measurable.comp measurable_prodMk_right
  rw [Measure.bind_apply hA T.aemeasurable,
    lintegral_map (T.measurable_coe hA) measurable_prodMk_right,
    Measure.bind_apply hA hmeas.aemeasurable]

/-- Evaluation of `binAvgKernel` on a measurable set `A ⊆ X`. -/
theorem binAvgKernel_apply' (P : StatePartition X M) {π : Measure X} [IsFiniteMeasure π]
    (T : Kernel (X × U) X) (hπ : ∀ i, 0 < π (P.bins i)) (i : Fin M) (u : U)
    {A : Set X} (hA : MeasurableSet A) :
    binAvgKernel P π T (i, u) A = (π (P.bins i))⁻¹ * ∫⁻ z in P.bins i, T (z, u) A ∂π := by
  have hmeas : Measurable fun z : X ↦ T (z, u) := T.measurable.comp measurable_prodMk_right
  rw [binAvgKernel_apply P T hπ i u, Measure.bind_apply hA hmeas.aemeasurable,
    lintegral_binCondMeasure]

/-- Bochner integral against `binAvgKernel P π T (i, u)` for an integrable function `f : X → ℝ`. -/
theorem integral_binAvgKernel (P : StatePartition X M) {π : Measure X} [IsFiniteMeasure π]
    (T : Kernel (X × U) X) (hπ : ∀ i, 0 < π (P.bins i)) (i : Fin M) (u : U)
    {f : X → ℝ} (hf : Integrable f (binAvgKernel P π T (i, u))) :
    ∫ y, f y ∂(binAvgKernel P π T (i, u)) =
      ∫ z, (∫ y, f y ∂(T (z, u))) ∂(binCondMeasure P π i) := by
  rw [binAvgKernel] at hf ⊢; have hcomp := hf.integral_comp
  rw [Kernel.integral_comp hf, binCondLiftKernel_apply P hπ i u]
  rw [binCondLiftKernel_apply P hπ i u] at hcomp
  exact integral_map measurable_prodMk_right.aemeasurable hcomp.aestronglyMeasurable

/-- Finite-state quantized controlled transition kernel `T^{π, M} : Kernel (Fin M × U) (Fin M)`
defined by pushing `binAvgKernel P π T` forward along `P.binIndex`. -/
noncomputable def quantizedKernel (P : StatePartition X M) (π : Measure X) (T : Kernel (X × U) X) :
    Kernel (Fin M × U) (Fin M) := (binAvgKernel P π T).map P.binIndex

/-- Definitional unfolding of `quantizedKernel`. -/
theorem quantizedKernel_def (P : StatePartition X M) (π : Measure X) (T : Kernel (X × U) X) :
    quantizedKernel P π T = (binAvgKernel P π T).map P.binIndex := by rw [quantizedKernel]

/-- Pointwise measure identity `quantizedKernel P π T (i, u) = (binAvgKernel ...).map P.binIndex`.
-/
theorem quantizedKernel_apply (P : StatePartition X M) (π : Measure X) (T : Kernel (X × U) X)
    (i : Fin M) (u : U) :
    quantizedKernel P π T (i, u) = (binAvgKernel P π T (i, u)).map P.binIndex := by
  rw [quantizedKernel_def, Kernel.map_apply _ P.measurable_binIndex]

/-- `quantizedKernel P π T` is a Markov kernel when `T` is Markov and `π` assigns positive bin
masses. -/
theorem isMarkovKernel_quantizedKernel (P : StatePartition X M) {π : Measure X} [IsFiniteMeasure π]
    (T : Kernel (X × U) X) [IsMarkovKernel T] (hπ : ∀ i, 0 < π (P.bins i)) :
    IsMarkovKernel (quantizedKernel P π T) := by
  have : IsMarkovKernel (binAvgKernel P π T) := isMarkovKernel_binAvgKernel P T hπ
  rw [quantizedKernel_def]; exact Kernel.IsMarkovKernel.map _ P.measurable_binIndex

/-- Transition probability formula `T^{π, M}({j} | i, u) = π(B_i)⁻¹ * ∫⁻_{B_i} T(B_j | z, u) dπ`.
-/
theorem quantizedKernel_singleton (P : StatePartition X M) {π : Measure X} [IsFiniteMeasure π]
    (T : Kernel (X × U) X) (hπ : ∀ i, 0 < π (P.bins i)) (i j : Fin M) (u : U) :
    quantizedKernel P π T (i, u) {j} =
      (π (P.bins i))⁻¹ * ∫⁻ z in P.bins i, T (z, u) (P.bins j) ∂π := by
  rw [quantizedKernel_apply, Measure.map_apply P.measurable_binIndex (MeasurableSet.singleton j),
    P.preimage_binIndex_singleton, binAvgKernel_apply' P T hπ i u (P.bins_measurable j)]

/-- Evaluation of `quantizedKernel` on any subset `A ⊆ Fin M`. -/
theorem quantizedKernel_apply_set (P : StatePartition X M) {π : Measure X} [IsFiniteMeasure π]
    (T : Kernel (X × U) X) (hπ : ∀ i, 0 < π (P.bins i)) (i : Fin M) (u : U) (A : Set (Fin M))
    [DecidablePred (· ∈ A)] :
    quantizedKernel P π T (i, u) A =
      ∑ j ∈ Finset.univ.filter (· ∈ A),
        (π (P.bins i))⁻¹ * ∫⁻ z in P.bins i, T (z, u) (P.bins j) ∂π := by
  have hA : A = ⋃ j ∈ Finset.univ.filter (· ∈ A), ({j} : Set (Fin M)) := by ext j; simp
  conv_lhs => rw [hA]
  rw [measure_biUnion_finset (fun j _ k _ hjk ↦ Set.disjoint_singleton.2 hjk)
    (fun j _ ↦ MeasurableSet.singleton j)]
  exact Finset.sum_congr rfl fun j _ ↦ quantizedKernel_singleton P T hπ i j u

/-- The finite-state quantized MDP `(quantizedCost P π c, quantizedKernel P π T)` is a
`BoundedMeasurableMDP` whenever `(c, T)` is a `BoundedMeasurableMDP`. -/
theorem BoundedMeasurableMDP.quantized (P : StatePartition X M) {π : Measure X}
    [IsFiniteMeasure π] {c : X × U → ℝ} {T : Kernel (X × U) X}
    (h : BoundedMeasurableMDP c T) (hπ : ∀ i, 0 < π (P.bins i)) :
    BoundedMeasurableMDP (quantizedCost P π c) (quantizedKernel P π T) := by
  have : IsMarkovKernel T := h.isMarkov; obtain ⟨B, hB⟩ := h.cost_bdd
  exact ⟨isMarkovKernel_quantizedKernel P T hπ, quantizedCost_nonneg P π h.cost_nonneg,
    ⟨max 0 B, fun p ↦ abs_quantizedCost_le P hπ (le_max_left 0 B)
      (fun q ↦ (hB q).trans (le_max_right 0 B)) p⟩,
    measurable_quantizedCost P π h.cost_measurable hπ⟩

end QuantizedKernel

/-! ### 3. Piecewise Constant Extension I and Approximation Error Bounds -/

section ExtensionI

section CostAndPolicy

variable {X U : Type*} [MeasurableSpace X] {M : ℕ}

/-- Piecewise constant extension I of a finite-state cost function `cFin : Fin M × U → ℝ` to
`X × U`, sending `(x, u)` to `cFin (P.binIndex x, u)`. -/
noncomputable def extICost (P : StatePartition X M) (cFin : Fin M × U → ℝ) (p : X × U) : ℝ :=
  cFin (P.binIndex p.1, p.2)

/-- Definitional unfolding of `extICost`. -/
theorem extICost_def (P : StatePartition X M) (cFin : Fin M × U → ℝ) :
    extICost P cFin = fun p ↦ cFin (P.binIndex p.1, p.2) := by funext p; rw [extICost]

@[simp] theorem extICost_apply (P : StatePartition X M) (cFin : Fin M × U → ℝ) (p : X × U) :
    extICost P cFin p = cFin (P.binIndex p.1, p.2) := by rw [extICost_def]

/-- Evaluation of `extICost` on a state `x ∈ P.bins i`. -/
theorem extICost_of_mem (P : StatePartition X M) (cFin : Fin M × U → ℝ) {x : X} {i : Fin M}
    (hx : x ∈ P.bins i) (u : U) : extICost P cFin (x, u) = cFin (i, u) := by
  rw [extICost_apply, P.binIndex_of_mem hx]

/-- Evaluation of `extICost` at bin representative `P.reps i`. -/
theorem extICost_reps (P : StatePartition X M) (cFin : Fin M × U → ℝ) (i : Fin M) (u : U) :
    extICost P cFin (P.reps i, u) = cFin (i, u) := by rw [extICost_apply, P.binIndex_reps]

/-- Measurability of `extICost P cFin` when `cFin` is measurable. -/
theorem measurable_extICost [MeasurableSpace U] (P : StatePartition X M) {cFin : Fin M × U → ℝ}
    (hc : Measurable cFin) : Measurable (extICost P cFin) := by
  rw [extICost_def]
  exact hc.comp ((P.measurable_binIndex.comp measurable_fst).prodMk measurable_snd)

/-- Exact isometry of supremum norm under piecewise constant extension I of finite-state costs:
`‖extICost P c₁ - extICost P c₂‖_∞ = ‖c₁ - c₂‖_∞`. -/
theorem supNorm_extICost_sub_eq (P : StatePartition X M) (c₁ c₂ : Fin M × U → ℝ) :
    supNorm (fun p : X × U ↦ extICost P c₁ p - extICost P c₂ p) =
      supNorm (fun q : Fin M × U ↦ c₁ q - c₂ q) := by
  rw [supNorm_def, supNorm_def]; congr 1; ext r; simp only [mem_range, extICost_apply]
  exact ⟨fun ⟨⟨x, u⟩, hr⟩ ↦ ⟨(P.binIndex x, u), hr⟩,
    fun ⟨⟨i, u⟩, hr⟩ ↦ ⟨(P.reps i, u), by simpa [P.binIndex_reps] using hr⟩⟩

/-- Piecewise constant extension I of a finite-state policy `g : Fin M → U` to `X → U`, sending
`x` to `g (P.binIndex x)`. -/
noncomputable def extIPolicy (P : StatePartition X M) (g : Fin M → U) (x : X) : U :=
  g (P.binIndex x)

/-- Definitional unfolding of `extIPolicy`. -/
theorem extIPolicy_def (P : StatePartition X M) (g : Fin M → U) :
    extIPolicy P g = fun x ↦ g (P.binIndex x) := by funext x; rw [extIPolicy]

@[simp] theorem extIPolicy_apply (P : StatePartition X M) (g : Fin M → U) (x : X) :
    extIPolicy P g x = g (P.binIndex x) := by rw [extIPolicy_def]

/-- Evaluation of `extIPolicy` on a state `x ∈ P.bins i`. -/
theorem extIPolicy_of_mem (P : StatePartition X M) (g : Fin M → U) {x : X} {i : Fin M}
    (hx : x ∈ P.bins i) : extIPolicy P g x = g i := by rw [extIPolicy_apply, P.binIndex_of_mem hx]

/-- Evaluation of `extIPolicy` at bin representative `P.reps i`. -/
theorem extIPolicy_reps (P : StatePartition X M) (g : Fin M → U) (i : Fin M) :
    extIPolicy P g (P.reps i) = g i := by rw [extIPolicy_apply, P.binIndex_reps]

/-- Every extended policy `extIPolicy P g` is measurable. -/
theorem measurable_extIPolicy [MeasurableSpace U] (P : StatePartition X M) (g : Fin M → U) :
    Measurable (extIPolicy P g) := by
  rw [extIPolicy_def]; exact (measurable_of_finite g).comp P.measurable_binIndex

end CostAndPolicy

section KernelI

variable {X U : Type*} [MeasurableSpace X] [MeasurableSpace U] {M : ℕ}

/-- Piecewise constant extension I `T̄^{π, M} : Kernel (X × U) X` of the quantized controlled
transition kernel, averaging `T (z, u)` over `z ∈ B_{binIndex(x)}` against `binCondMeasure P π`. -/
noncomputable def extIKernel (P : StatePartition X M) (π : Measure X) (T : Kernel (X × U) X) :
    Kernel (X × U) X :=
  (binAvgKernel P π T).comap (fun p : X × U ↦ (P.binIndex p.1, p.2))
    ((P.measurable_binIndex.comp measurable_fst).prodMk measurable_snd)

/-- Definitional unfolding of `extIKernel`. -/
theorem extIKernel_def (P : StatePartition X M) (π : Measure X) (T : Kernel (X × U) X) :
    extIKernel P π T =
      (binAvgKernel P π T).comap (fun p : X × U ↦ (P.binIndex p.1, p.2))
        ((P.measurable_binIndex.comp measurable_fst).prodMk measurable_snd) := by rw [extIKernel]

/-- `extIKernel` evaluates to `binAvgKernel` at `(P.binIndex x, u)`. -/
theorem extIKernel_eq_binAvgKernel (P : StatePartition X M) (π : Measure X)
    (T : Kernel (X × U) X) (x : X) (u : U) :
    extIKernel P π T (x, u) = binAvgKernel P π T (P.binIndex x, u) := by
  rw [extIKernel_def, Kernel.comap_apply]

/-- Pointwise measure formula `extIKernel P π T (x, u) = (binCondMeasure ...).bind (T (·, u))`. -/
theorem extIKernel_apply (P : StatePartition X M) {π : Measure X} [IsFiniteMeasure π]
    (T : Kernel (X × U) X) (hπ : ∀ i, 0 < π (P.bins i)) (x : X) (u : U) :
    extIKernel P π T (x, u) = (binCondMeasure P π (P.binIndex x)).bind (fun z ↦ T (z, u)) := by
  rw [extIKernel_eq_binAvgKernel, binAvgKernel_apply P T hπ]

/-- Exact measurable-set transition formula for `extIKernel`:
`T̄^{π, M}(A | x, u) = π(B_{binIndex(x)})⁻¹ * ∫⁻_{B_{binIndex(x)}} T(A | z, u) dπ(z)`. -/
theorem extIKernel_apply' (P : StatePartition X M) {π : Measure X} [IsFiniteMeasure π]
    (T : Kernel (X × U) X) (hπ : ∀ i, 0 < π (P.bins i)) (x : X) (u : U)
    {A : Set X} (hA : MeasurableSet A) :
    extIKernel P π T (x, u) A =
      (π (P.bins (P.binIndex x)))⁻¹ * ∫⁻ z in P.bins (P.binIndex x), T (z, u) A ∂π := by
  rw [extIKernel_eq_binAvgKernel, binAvgKernel_apply' P T hπ _ _ hA]

/-- Evaluation of `extIKernel` on a state `x ∈ P.bins i` and measurable set `A`. -/
theorem extIKernel_of_mem (P : StatePartition X M) {π : Measure X} [IsFiniteMeasure π]
    (T : Kernel (X × U) X) (hπ : ∀ i, 0 < π (P.bins i)) {x : X} {i : Fin M}
    (hx : x ∈ P.bins i) (u : U) {A : Set X} (hA : MeasurableSet A) :
    extIKernel P π T (x, u) A = (π (P.bins i))⁻¹ * ∫⁻ z in P.bins i, T (z, u) A ∂π := by
  rw [extIKernel_apply' P T hπ x u hA, P.binIndex_of_mem hx]

/-- `extIKernel P π T` is a Markov kernel when `T` is Markov and `π` assigns positive bin masses. -/
theorem isMarkovKernel_extIKernel (P : StatePartition X M) {π : Measure X} [IsFiniteMeasure π]
    (T : Kernel (X × U) X) [IsMarkovKernel T] (hπ : ∀ i, 0 < π (P.bins i)) :
    IsMarkovKernel (extIKernel P π T) := by
  have : IsMarkovKernel (binAvgKernel P π T) := isMarkovKernel_binAvgKernel P T hπ
  rw [extIKernel_def]; infer_instance

/-- Bochner expectation formula under `extIKernel`. -/
theorem integral_extIKernel (P : StatePartition X M) {π : Measure X} [IsFiniteMeasure π]
    (T : Kernel (X × U) X) (hπ : ∀ i, 0 < π (P.bins i)) (x : X) (u : U)
    {f : X → ℝ} (hf : Integrable f (extIKernel P π T (x, u))) :
    ∫ y, f y ∂(extIKernel P π T (x, u)) =
      ∫ z, (∫ y, f y ∂(T (z, u))) ∂(binCondMeasure P π (P.binIndex x)) := by
  rw [extIKernel_eq_binAvgKernel] at hf ⊢; exact integral_binAvgKernel P T hπ (P.binIndex x) u hf

/-- Pushing `extIKernel P π T (x, u)` forward along `P.binIndex` recovers `quantizedKernel P π T`.
-/
theorem map_binIndex_extIKernel (P : StatePartition X M) (π : Measure X)
    (T : Kernel (X × U) X) (x : X) (u : U) :
    (extIKernel P π T (x, u)).map P.binIndex = quantizedKernel P π T (P.binIndex x, u) := by
  rw [extIKernel_eq_binAvgKernel, quantizedKernel_apply]

/-- Piecewise constant extension I preserves `BoundedMeasurableMDP`. -/
theorem BoundedMeasurableMDP.extI (P : StatePartition X M) {π : Measure X} [IsFiniteMeasure π]
    {c : X × U → ℝ} {T : Kernel (X × U) X} (h : BoundedMeasurableMDP c T)
    (hπ : ∀ i, 0 < π (P.bins i)) :
    BoundedMeasurableMDP (extICost P (quantizedCost P π c)) (extIKernel P π T) := by
  have : IsMarkovKernel T := h.isMarkov
  have hfin := h.quantized P hπ
  obtain ⟨B, hB⟩ := hfin.cost_bdd
  exact ⟨isMarkovKernel_extIKernel P T hπ, fun _ ↦ hfin.cost_nonneg _,
    ⟨B, fun _ ↦ hB _⟩, measurable_extICost P hfin.cost_measurable⟩

/-- **Minorization preservation under Extension I**: if `T` satisfies `Minorization T ρ ε`, then
`extIKernel P π T` also satisfies `Minorization (extIKernel P π T) ρ ε`. -/
theorem Minorization.extIKernel (P : StatePartition X M) {π : Measure X} [IsFiniteMeasure π]
    {T : Kernel (X × U) X} {ρ : Measure X} {ε : ℝ} (h : Minorization T ρ ε)
    (hπ : ∀ i, 0 < π (P.bins i)) :
    Minorization (Papers.arxiv_2410_14116.extIKernel P π T) ρ ε where
  rho_prob := h.rho_prob
  eps_pos := h.eps_pos
  minorize x u A hA := by
    have : IsProbabilityMeasure (binCondMeasure P π (P.binIndex x)) :=
      isProbabilityMeasure_binCondMeasure P (hπ (P.binIndex x))
    have hmeas : Measurable fun z : X ↦ T (z, u) := T.measurable.comp measurable_prodMk_right
    rw [extIKernel_eq_binAvgKernel, binAvgKernel_apply P T hπ,
      Measure.bind_apply hA hmeas.aemeasurable]
    calc ENNReal.ofReal ε * ρ A
        = ∫⁻ _z, ENNReal.ofReal ε * ρ A ∂(binCondMeasure P π (P.binIndex x)) := by simp
      _ ≤ ∫⁻ z, T (z, u) A ∂(binCondMeasure P π (P.binIndex x)) :=
          lintegral_mono fun z ↦ h.minorize z u A hA

end KernelI

section ErrorBoundsI

/-- **Cost approximation bound for Piecewise Constant Extension I**:
if `x ↦ c (x, u)` is `Lc`-Lipschitz for each `u`, measurable in `x`, and uniformly bounded, all
bins of `P` are bounded, and `π` assigns positive mass to every bin, then
`‖c - extICost P (quantizedCost P π c)‖_∞ ≤ Lc * P.quantizationError`. -/
theorem supNorm_sub_extICost_le {X U : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {M : ℕ} (P : StatePartition X M) {π : Measure X} [IsFiniteMeasure π]
    {c : X × U → ℝ} {Lc : ℝ≥0} (hLip : ∀ u : U, LipschitzWith Lc (fun x ↦ c (x, u)))
    (hc_meas : ∀ u : U, Measurable (fun x ↦ c (x, u))) (hc_bdd : ∃ B : ℝ, ∀ p, |c p| ≤ B)
    (hbdd : ∀ i, Bornology.IsBounded (P.bins i)) (hπ : ∀ i, 0 < π (P.bins i)) :
    supNorm (fun p : X × U ↦ c p - extICost P (quantizedCost P π c) p) ≤
      (Lc : ℝ) * P.quantizationError := by
  refine supNorm_le (mul_nonneg (NNReal.coe_nonneg Lc) P.quantizationError_nonneg) ?_
  rintro ⟨x, u⟩
  have : IsProbabilityMeasure (binCondMeasure P π (P.binIndex x)) :=
    isProbabilityMeasure_binCondMeasure P (hπ (P.binIndex x))
  obtain ⟨B, hB⟩ := hc_bdd
  have hint : Integrable (fun z ↦ c (z, u)) (binCondMeasure P π (P.binIndex x)) :=
    Integrable.of_bound (hc_meas u).aestronglyMeasurable B
      (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using hB (z, u))
  have hsub : c (x, u) - extICost P (quantizedCost P π c) (x, u) =
      ∫ z, (c (x, u) - c (z, u)) ∂(binCondMeasure P π (P.binIndex x)) := by
    rw [extICost_apply, quantizedCost_apply, integral_sub (integrable_const (c (x, u))) hint]; simp
  rw [hsub]
  have hae : ∀ᵐ z ∂(binCondMeasure P π (P.binIndex x)), |c (x, u) - c (z, u)| ≤
      (Lc : ℝ) * P.quantizationError := by
    filter_upwards [ae_mem_bins_binCondMeasure P π (P.binIndex x)] with z hz
    calc |c (x, u) - c (z, u)| = dist (c (x, u)) (c (z, u)) := (Real.dist_eq _ _).symm
      _ ≤ (Lc : ℝ) * dist x z := (hLip u).dist_le_mul x z
      _ ≤ (Lc : ℝ) * P.quantizationError := mul_le_mul_of_nonneg_left
            (P.dist_le_quantizationError_of_mem hbdd (P.mem_bins_binIndex x) hz)
            (NNReal.coe_nonneg Lc)
  calc |∫ z, (c (x, u) - c (z, u)) ∂(binCondMeasure P π (P.binIndex x))|
      ≤ ∫ z, |c (x, u) - c (z, u)| ∂(binCondMeasure P π (P.binIndex x)) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _z, (Lc : ℝ) * P.quantizationError ∂(binCondMeasure P π (P.binIndex x)) :=
        integral_mono_ae ((integrable_const (c (x, u))).sub hint).abs (integrable_const _) hae
    _ = (Lc : ℝ) * P.quantizationError := by simp

/-- **Kernel Wasserstein-1 bound for Piecewise Constant Extension I (pointwise)**:
under statewise `LT`-Wasserstein-Lipschitzness of `T`, bounded bins, and finite first moment of
`T (x, u)`, `W_1(T (x, u), extIKernel P π T (x, u)) ≤ LT * ofReal P.quantizationError`. -/
theorem wassersteinEDist_extIKernel_le {X U : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X] [StandardBorelSpace X]
    [MeasurableSpace U] {M : ℕ} (P : StatePartition X M) {π : Measure X} [IsFiniteMeasure π]
    {T : Kernel (X × U) X} [IsMarkovKernel T] {LT : ℝ≥0}
    (hLip : ∀ u : U, ∀ x y : X,
      TauCeti.wassersteinEDist 1 (T (x, u)) (T (y, u)) ≤ (LT : ℝ≥0∞) * edist x y)
    (hbdd : ∀ i, Bornology.IsBounded (P.bins i)) (hπ : ∀ i, 0 < π (P.bins i))
    {x : X} {u : U} (hmom : TauCeti.HasFiniteMoment 1 (T (x, u))) :
    TauCeti.wassersteinEDist 1 (T (x, u)) (extIKernel P π T (x, u)) ≤
      (LT : ℝ≥0∞) * ENNReal.ofReal P.quantizationError := by
  have : IsProbabilityMeasure (binCondMeasure P π (P.binIndex x)) :=
    isProbabilityMeasure_binCondMeasure P (hπ (P.binIndex x))
  let κ : Kernel X X := T.comap (Prod.mk · u) measurable_prodMk_right
  have hcomp : extIKernel P π T (x, u) = κ ∘ₘ binCondMeasure P π (P.binIndex x) := by
    rw [extIKernel_apply P T hπ x u]; rfl
  have hμmom : TauCeti.HasFiniteMoment 1 (binCondMeasure P π (P.binIndex x)) :=
    TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded x (hbdd (P.binIndex x))
      (ae_mem_bins_binCondMeasure P π (P.binIndex x))
  have hκx : κ x = T (x, u) := rfl
  have hmix_mom : TauCeti.HasFiniteMoment 1 (κ ∘ₘ binCondMeasure P π (P.binIndex x)) :=
    hμmom.comp_kernel le_rfl (x₀ := x) (ae_of_all _ fun z ↦ hLip u x z) (hκx.symm ▸ hmom)
  let μprod := (Measure.dirac x).prod (binCondMeasure P π (P.binIndex x))
  have : IsProbabilityMeasure μprod := inferInstance
  have hcoup : TauCeti.IsCoupling μprod (Measure.dirac x) (binCondMeasure P π (P.binIndex x)) :=
    TauCeti.isCoupling_prod _ _
  have hdirac : κ ∘ₘ Measure.dirac x = T (x, u) := by
    rw [Measure.comp_eq_comp_const_apply, Kernel.comp_apply, Kernel.const_apply,
      Measure.dirac_bind κ.measurable]; rfl
  set C : ℝ≥0∞ := (LT : ℝ≥0∞) * ENNReal.ofReal P.quantizationError
  have hae : ∀ᵐ q ∂μprod, TauCeti.wassersteinEDist 1 (κ q.1) (κ q.2) ≤ C := by
    have hprod_ae : ∀ᵐ q ∂μprod, q.1 = x ∧ q.2 ∈ P.bins (P.binIndex x) := by
      have hsub : {q : X × X | ¬(q.1 = x ∧ q.2 ∈ P.bins (P.binIndex x))} ⊆
          (({x}ᶜ : Set X) ×ˢ Set.univ) ∪ (Set.univ ×ˢ (P.bins (P.binIndex x))ᶜ) := by
        rintro ⟨y, z⟩ h
        by_cases hy : y = x
        · exact Or.inr ⟨trivial, fun hz ↦ h ⟨hy, hz⟩⟩
        · exact Or.inl ⟨hy, trivial⟩
      rw [ae_iff]
      refine measure_mono_null hsub (measure_union_null ?_ ?_)
      · rw [Measure.prod_prod, Measure.dirac_apply,
          Set.indicator_of_notMem (Set.notMem_compl_iff.2 rfl), zero_mul]
      · rw [Measure.prod_prod, binCondMeasure_compl_bins, mul_zero]
    filter_upwards [hprod_ae] with ⟨y, z⟩ ⟨hy, hz⟩
    rw [hy]
    exact (hLip u x z).trans (mul_le_mul_right
      (P.edist_le_ofReal_quantizationError_of_mem hbdd (P.mem_bins_binIndex x) hz) (LT : ℝ≥0∞))
  rw [hcomp, ← hdirac]
  refine (TauCeti.wassersteinEDist_comp_le_eLpNorm le_rfl ENNReal.one_ne_top
    (hdirac.symm ▸ hmom) hmix_mom hcoup hae).trans ?_
  rw [eLpNorm_const C one_ne_zero (NeZero.ne μprod)]; simp

/-- Automatic finite moment of any probability measure `ν` when all bins of `P` are bounded. -/
theorem hasFiniteMoment_of_bounded_bins {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {M : ℕ} (P : StatePartition X M)
    (hbdd : ∀ i, Bornology.IsBounded (P.bins i))
    (ν : Measure X) [IsProbabilityMeasure ν] (q : ℝ≥0∞) :
    TauCeti.HasFiniteMoment q ν := by
  obtain ⟨x₀⟩ := Measure.nonempty_of_neZero ν
  exact TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded x₀ (P.isBounded_univ_of_bins hbdd)
    (ae_of_all _ fun _ ↦ mem_univ _)

/-- **Kernel Wasserstein-1 bound for Piecewise Constant Extension I (`d_{W_1}` form)**:
`d_{W_1}(T, extIKernel P π T) ≤ LT * ofReal P.quantizationError`. -/
theorem kernelWassersteinEDist_extIKernel_le {X U : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    [StandardBorelSpace X] [MeasurableSpace U] {M : ℕ} (P : StatePartition X M)
    {π : Measure X} [IsFiniteMeasure π] {T : Kernel (X × U) X} [IsMarkovKernel T] {LT : ℝ≥0}
    (hLip : ∀ u : U, ∀ x y : X,
      TauCeti.wassersteinEDist 1 (T (x, u)) (T (y, u)) ≤ (LT : ℝ≥0∞) * edist x y)
    (hbdd : ∀ i, Bornology.IsBounded (P.bins i)) (hπ : ∀ i, 0 < π (P.bins i)) :
    kernelWassersteinEDist T (extIKernel P π T) ≤
      (LT : ℝ≥0∞) * ENNReal.ofReal P.quantizationError := by
  rw [kernelWassersteinEDist_le_iff]; rintro ⟨x, u⟩
  exact wassersteinEDist_extIKernel_le P hLip hbdd hπ
    (hasFiniteMoment_of_bounded_bins P hbdd (T (x, u)) 1)

/-- Symmetric form `d_{W_1}(extIKernel P π T, T) ≤ LT * ofReal P.quantizationError`. -/
theorem kernelWassersteinEDist_extIKernel_left_le {X U : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    [StandardBorelSpace X] [MeasurableSpace U] {M : ℕ} (P : StatePartition X M)
    {π : Measure X} [IsFiniteMeasure π] {T : Kernel (X × U) X} [IsMarkovKernel T] {LT : ℝ≥0}
    (hLip : ∀ u : U, ∀ x y : X,
      TauCeti.wassersteinEDist 1 (T (x, u)) (T (y, u)) ≤ (LT : ℝ≥0∞) * edist x y)
    (hbdd : ∀ i, Bornology.IsBounded (P.bins i)) (hπ : ∀ i, 0 < π (P.bins i)) :
    kernelWassersteinEDist (extIKernel P π T) T ≤
      (LT : ℝ≥0∞) * ENNReal.ofReal P.quantizationError := by
  rw [kernelWassersteinEDist_symm (by fun_prop)]
  exact kernelWassersteinEDist_extIKernel_le P hLip hbdd hπ

/-- **Combined approximation error bounds for Piecewise Constant Extension I**:
simultaneous supremum-norm cost bound and `d_{W_1}` kernel bound under statewise Lipschitzness and
bounded bins. -/
theorem lemma_piecewise_constant_extension_error {X U : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    [StandardBorelSpace X] [MeasurableSpace U] {M : ℕ} (P : StatePartition X M)
    {π : Measure X} [IsFiniteMeasure π] {c : X × U → ℝ} {T : Kernel (X × U) X} [IsMarkovKernel T]
    {Lc LT : ℝ≥0} (hLip_c : ∀ u : U, LipschitzWith Lc (fun x ↦ c (x, u)))
    (hc_bdd : ∃ B : ℝ, ∀ p, |c p| ≤ B)
    (hLip_T : ∀ u : U, ∀ x y : X,
      TauCeti.wassersteinEDist 1 (T (x, u)) (T (y, u)) ≤ (LT : ℝ≥0∞) * edist x y)
    (hbdd : ∀ i, Bornology.IsBounded (P.bins i)) (hπ : ∀ i, 0 < π (P.bins i)) :
    supNorm (fun p : X × U ↦ c p - extICost P (quantizedCost P π c) p) ≤
        (Lc : ℝ) * P.quantizationError ∧
      kernelWassersteinEDist T (extIKernel P π T) ≤
        (LT : ℝ≥0∞) * ENNReal.ofReal P.quantizationError :=
  ⟨supNorm_sub_extICost_le P hLip_c (fun u ↦ (hLip_c u).continuous.measurable) hc_bdd hbdd hπ,
    kernelWassersteinEDist_extIKernel_le P hLip_T hbdd hπ⟩

end ErrorBoundsI

end ExtensionI

/-! ### 4. Piecewise Constant Extension II and Approximation Error Bounds -/

section ExtensionII

section DefsII

variable {X U : Type*} [MeasurableSpace X] [MeasurableSpace U] {M : ℕ}

/-- Piecewise constant extension II `S̃ : Kernel (X × U) X` of a finite-state controlled transition
kernel `S : Kernel (Fin M × U) (Fin M)`, pushing `S (P.binIndex x, u)` forward along `P.reps`. -/
noncomputable def extIIKernel (P : StatePartition X M) (S : Kernel (Fin M × U) (Fin M)) :
    Kernel (X × U) X :=
  (S.comap (fun p : X × U ↦ (P.binIndex p.1, p.2))
    ((P.measurable_binIndex.comp measurable_fst).prodMk measurable_snd)).map P.reps

/-- Definitional unfolding of `extIIKernel`. -/
theorem extIIKernel_def (P : StatePartition X M) (S : Kernel (Fin M × U) (Fin M)) :
    extIIKernel P S =
      (S.comap (fun p : X × U ↦ (P.binIndex p.1, p.2))
        ((P.measurable_binIndex.comp measurable_fst).prodMk measurable_snd)).map P.reps := by
  rw [extIIKernel]

/-- Pointwise measure identity `extIIKernel P S (x, u) = (S (P.binIndex x, u)).map P.reps`. -/
theorem extIIKernel_apply (P : StatePartition X M) (S : Kernel (Fin M × U) (Fin M))
    (x : X) (u : U) :
    extIIKernel P S (x, u) = (S (P.binIndex x, u)).map P.reps := by
  rw [extIIKernel_def, Kernel.map_apply _ (measurable_of_finite P.reps), Kernel.comap_apply]

/-- `extIIKernel P S` is a Markov kernel whenever `S` is a Markov kernel. -/
instance instIsMarkovKernelExtIIKernel (P : StatePartition X M)
    (S : Kernel (Fin M × U) (Fin M)) [IsMarkovKernel S] :
    IsMarkovKernel (extIIKernel P S) := by
  rw [extIIKernel_def]; exact Kernel.IsMarkovKernel.map _ (measurable_of_finite P.reps)

/-- Exact finite-sum evaluation of `extIIKernel P S` on a measurable set `A ⊆ X`:
`S̃(A | x, u) = ∑ j : Fin M, S({j} | binIndex(x), u) * A.indicator 1 (y_j)`. -/
theorem extIIKernel_apply_set (P : StatePartition X M) (S : Kernel (Fin M × U) (Fin M))
    (x : X) (u : U) {A : Set X} (hA : MeasurableSet A) :
    extIIKernel P S (x, u) A =
      ∑ j : Fin M, S (P.binIndex x, u) {j} * A.indicator 1 (P.reps j) := by
  rw [extIIKernel_apply, Measure.map_apply (measurable_of_finite P.reps) hA,
    ← lintegral_indicator_one ((measurable_of_finite P.reps) hA), lintegral_fintype]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]; rfl

/-- Evaluation of `extIIKernel P S` on a state `x ∈ P.bins i` and measurable set `A ⊆ X`. -/
theorem extIIKernel_of_mem (P : StatePartition X M) (S : Kernel (Fin M × U) (Fin M))
    {x : X} {i : Fin M} (hx : x ∈ P.bins i) (u : U) {A : Set X} (hA : MeasurableSet A) :
    extIIKernel P S (x, u) A = ∑ j : Fin M, S (i, u) {j} * A.indicator 1 (P.reps j) := by
  rw [extIIKernel_apply_set P S x u hA, P.binIndex_of_mem hx]

/-- Bochner integral against `extIIKernel P S (x, u)` as a finite-state integral on `Fin M`. -/
theorem integral_extIIKernel_eq_integral (P : StatePartition X M)
    (S : Kernel (Fin M × U) (Fin M)) (x : X) (u : U) {f : X → ℝ}
    (hf : AEStronglyMeasurable f (extIIKernel P S (x, u))) :
    ∫ y, f y ∂(extIIKernel P S (x, u)) = ∫ j, f (P.reps j) ∂(S (P.binIndex x, u)) := by
  rw [extIIKernel_apply] at hf ⊢
  exact integral_map (measurable_of_finite P.reps).aemeasurable hf

/-- Explicit finite-sum Bochner expectation formula for `extIIKernel P S`:
`∫ y, f y ∂(extIIKernel P S (x, u)) = ∑ j : Fin M, (S (P.binIndex x, u)).real {j} * f (P.reps j)`.
-/
theorem integral_extIIKernel (P : StatePartition X M)
    (S : Kernel (Fin M × U) (Fin M)) [IsMarkovKernel S] (x : X) (u : U)
    {f : X → ℝ} (hf : Measurable f) :
    ∫ y, f y ∂(extIIKernel P S (x, u)) =
      ∑ j : Fin M, (S (P.binIndex x, u)).real {j} * f (P.reps j) := by
  rw [integral_extIIKernel_eq_integral P S x u hf.aestronglyMeasurable,
    integral_fintype (hf := Integrable.of_finite)]
  simp only [smul_eq_mul]

/-- Pushing `extIIKernel P S (x, u)` forward along `P.binIndex` recovers `S (P.binIndex x, u)`. -/
theorem map_binIndex_extIIKernel (P : StatePartition X M) (S : Kernel (Fin M × U) (Fin M))
    (x : X) (u : U) :
    (extIIKernel P S (x, u)).map P.binIndex = S (P.binIndex x, u) := by
  rw [extIIKernel_apply, Measure.map_map P.measurable_binIndex (measurable_of_finite P.reps),
    show P.binIndex ∘ P.reps = id from funext P.binIndex_reps, Measure.map_id]

/-- Piecewise constant extension II preserves `BoundedMeasurableMDP`. -/
theorem BoundedMeasurableMDP.extII (P : StatePartition X M)
    {cFin : Fin M × U → ℝ} {S : Kernel (Fin M × U) (Fin M)} (h : BoundedMeasurableMDP cFin S) :
    BoundedMeasurableMDP (extICost P cFin) (extIIKernel P S) := by
  have : IsMarkovKernel S := h.isMarkov
  obtain ⟨B, hB⟩ := h.cost_bdd
  exact ⟨inferInstance, fun _ ↦ h.cost_nonneg _, ⟨B, fun _ ↦ hB _⟩,
    measurable_extICost P h.cost_measurable⟩

/-- Exact preservation of the test-function kernel discrepancy `d_f` under Extension II:
`d_f(extIIKernel P S₁, extIIKernel P S₂) = d_{f ∘ P.reps}(S₁, S₂)` for measurable `f : X → ℝ`. -/
theorem kernelFunDist_extIIKernel_eq (P : StatePartition X M)
    (S₁ S₂ : Kernel (Fin M × U) (Fin M)) (f : X → ℝ) (hf : Measurable f) :
    kernelFunDist f (extIIKernel P S₁) (extIIKernel P S₂) =
      kernelFunDist (f ∘ P.reps) S₁ S₂ := by
  rw [kernelFunDist_def, kernelFunDist_def]; congr 1; ext r; simp only [mem_range]
  refine ⟨fun ⟨⟨x, u⟩, hr⟩ ↦ ⟨(P.binIndex x, u), ?_⟩, fun ⟨⟨i, u⟩, hr⟩ ↦ ⟨(P.reps i, u), ?_⟩⟩
  · rwa [integral_extIIKernel_eq_integral P S₁ x u hf.aestronglyMeasurable,
      integral_extIIKernel_eq_integral P S₂ x u hf.aestronglyMeasurable] at hr
  · rwa [integral_extIIKernel_eq_integral P S₁ (P.reps i) u hf.aestronglyMeasurable,
      integral_extIIKernel_eq_integral P S₂ (P.reps i) u hf.aestronglyMeasurable, P.binIndex_reps]

/-- Structural identity: `extIIKernel P (quantizedKernel P π T) (x, u)` is the pushforward of
`extIKernel P π T (x, u)` along the quantizer `P.quantizer`. -/
theorem extIIKernel_quantizedKernel_eq_map_quantizer (P : StatePartition X M) (π : Measure X)
    (T : Kernel (X × U) X) (x : X) (u : U) :
    extIIKernel P (quantizedKernel P π T) (x, u) =
      (extIKernel P π T (x, u)).map P.quantizer := by
  rw [extIIKernel_apply, ← map_binIndex_extIKernel,
    Measure.map_map (measurable_of_finite P.reps) P.measurable_binIndex]; rfl

end DefsII

section ErrorBoundsII

/-- Displacement bound in `W_1` for pushing any probability measure `μ` forward along `P.quantizer`
when `edist` is jointly measurable and all bins are bounded. -/
theorem wassersteinEDist_map_quantizer_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) {M : ℕ}
    (P : StatePartition X M) (μ : Measure X) [IsProbabilityMeasure μ]
    (hbdd : ∀ i, Bornology.IsBounded (P.bins i)) :
    TauCeti.wassersteinEDist 1 μ (μ.map P.quantizer) ≤ ENNReal.ofReal P.quantizationError := by
  refine (TauCeti.wassersteinEDist_map_le hd P.measurable_quantizer.aemeasurable 1).trans ?_
  have hm : Measurable fun y : X ↦ edist y (P.quantizer y) :=
    hd.comp (measurable_id.prodMk P.measurable_quantizer)
  rw [eLpNorm_one_eq_lintegral_eNorm (μ := μ) hm.aestronglyMeasurable]
  calc ∫⁻ y, ‖edist y (P.quantizer y)‖ₑ ∂μ
      ≤ ∫⁻ _y, ENNReal.ofReal P.quantizationError ∂μ :=
        lintegral_mono fun y ↦ by simpa using P.edist_quantizer_le hbdd y
    _ = ENNReal.ofReal P.quantizationError := by simp

/-- **Wasserstein-1 distance between Extension I and Extension II**:
`W_1(extIKernel P π T (x, u), extIIKernel P (quantizedKernel P π T) (x, u)) ≤ ofReal δ_M`. -/
theorem wassersteinEDist_extIKernel_extIIKernel_le {X U : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    [MeasurableSpace U] {M : ℕ} (P : StatePartition X M) {π : Measure X} [IsFiniteMeasure π]
    (T : Kernel (X × U) X) [IsMarkovKernel T] (hbdd : ∀ i, Bornology.IsBounded (P.bins i))
    (hπ : ∀ i, 0 < π (P.bins i)) (x : X) (u : U) :
    TauCeti.wassersteinEDist 1 (extIKernel P π T (x, u))
        (extIIKernel P (quantizedKernel P π T) (x, u)) ≤
      ENNReal.ofReal P.quantizationError := by
  have : IsMarkovKernel (extIKernel P π T) := isMarkovKernel_extIKernel P T hπ
  rw [extIIKernel_quantizedKernel_eq_map_quantizer]
  exact wassersteinEDist_map_quantizer_le (by fun_prop) P _ hbdd

/-- Uniform `d_{W_1}` bound between Extension I and Extension II:
`d_{W_1}(extIKernel P π T, extIIKernel P (quantizedKernel P π T)) ≤ ofReal P.quantizationError`. -/
theorem kernelWassersteinEDist_extIKernel_extIIKernel_le {X U : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    [MeasurableSpace U] {M : ℕ} (P : StatePartition X M) {π : Measure X} [IsFiniteMeasure π]
    (T : Kernel (X × U) X) [IsMarkovKernel T]
    (hbdd : ∀ i, Bornology.IsBounded (P.bins i)) (hπ : ∀ i, 0 < π (P.bins i)) :
    kernelWassersteinEDist (extIKernel P π T) (extIIKernel P (quantizedKernel P π T)) ≤
      ENNReal.ofReal P.quantizationError :=
  (kernelWassersteinEDist_le_iff _ _ _).2 fun ⟨x, u⟩ ↦
    wassersteinEDist_extIKernel_extIIKernel_le P T hbdd hπ x u

/-- **Approximation bound for Piecewise Constant Extension II**:
under statewise `LT`-Wasserstein-Lipschitzness of `T`, bounded bins, and positive bin masses,
`d_{W_1}(extIIKernel P (quantizedKernel P π T), T) ≤ (1 + LT) * ofReal P.quantizationError`. -/
theorem kernelWassersteinEDist_extIIKernel_quantized_le {X U : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    [StandardBorelSpace X] [MeasurableSpace U] {M : ℕ} (P : StatePartition X M)
    {π : Measure X} [IsFiniteMeasure π] {T : Kernel (X × U) X} [IsMarkovKernel T] {LT : ℝ≥0}
    (hLip : ∀ u : U, ∀ x y : X,
      TauCeti.wassersteinEDist 1 (T (x, u)) (T (y, u)) ≤ (LT : ℝ≥0∞) * edist x y)
    (hbdd : ∀ i, Bornology.IsBounded (P.bins i)) (hπ : ∀ i, 0 < π (P.bins i)) :
    kernelWassersteinEDist (extIIKernel P (quantizedKernel P π T)) T ≤
      (1 + (LT : ℝ≥0∞)) * ENNReal.ofReal P.quantizationError := by
  have : IsMarkovKernel (extIKernel P π T) := isMarkovKernel_extIKernel P T hπ
  have hd : Measurable fun z : X × X ↦ edist z.1 z.2 := by fun_prop
  calc kernelWassersteinEDist (extIIKernel P (quantizedKernel P π T)) T
      ≤ kernelWassersteinEDist (extIIKernel P (quantizedKernel P π T)) (extIKernel P π T) +
          kernelWassersteinEDist (extIKernel P π T) T :=
        kernelWassersteinEDist_triangle hd _ (extIKernel P π T) _
    _ ≤ ENNReal.ofReal P.quantizationError +
          (LT : ℝ≥0∞) * ENNReal.ofReal P.quantizationError := by
        rw [kernelWassersteinEDist_symm hd (extIIKernel P (quantizedKernel P π T))]
        exact add_le_add (kernelWassersteinEDist_extIKernel_extIIKernel_le P T hbdd hπ)
          (kernelWassersteinEDist_extIKernel_left_le P hLip hbdd hπ)
    _ = (1 + (LT : ℝ≥0∞)) * ENNReal.ofReal P.quantizationError := by rw [add_mul, one_mul]

end ErrorBoundsII

end ExtensionII

/-! ### 5. Minorization Discretization -/

section MinorizationDiscretization

/-- Quantized minorant measure `τ^M = ρ.map P.quantizer` associated with a measure `ρ` and state
partition `P`. -/
noncomputable def quantizedMinorant {X : Type*} [MeasurableSpace X] {M : ℕ}
    (P : StatePartition X M) (ρ : Measure X) : Measure X := ρ.map P.quantizer

/-- Definitional unfolding of `quantizedMinorant`. -/
theorem quantizedMinorant_def {X : Type*} [MeasurableSpace X] {M : ℕ}
    (P : StatePartition X M) (ρ : Measure X) : quantizedMinorant P ρ = ρ.map P.quantizer := by
  rw [quantizedMinorant]

/-- `quantizedMinorant P ρ` is a probability measure whenever `ρ` is a probability measure. -/
instance instIsProbabilityMeasureQuantizedMinorant {X : Type*} [MeasurableSpace X] {M : ℕ}
    (P : StatePartition X M) (ρ : Measure X) [IsProbabilityMeasure ρ] :
    IsProbabilityMeasure (quantizedMinorant P ρ) :=
  ⟨by rw [quantizedMinorant_def, Measure.map_apply P.measurable_quantizer .univ,
    preimage_univ, measure_univ]⟩

/-- Exact finite-sum evaluation of `quantizedMinorant P ρ` on a measurable set `A ⊆ X`:
`τ^M(A) = ∑ j : Fin M, ρ(B_j) * A.indicator 1 (y_j)`. -/
theorem quantizedMinorant_apply {X : Type*} [MeasurableSpace X] {M : ℕ}
    (P : StatePartition X M) (ρ : Measure X) {A : Set X} (hA : MeasurableSet A) :
    quantizedMinorant P ρ A = ∑ j : Fin M, ρ (P.bins j) * A.indicator 1 (P.reps j) := by
  have hpush : ρ.map P.quantizer = (ρ.map P.binIndex).map P.reps := by
    rw [Measure.map_map (measurable_of_finite P.reps) P.measurable_binIndex]; rfl
  rw [quantizedMinorant_def, hpush, Measure.map_apply (measurable_of_finite P.reps) hA,
    ← lintegral_indicator_one ((measurable_of_finite P.reps) hA), lintegral_fintype]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Measure.map_apply P.measurable_binIndex (MeasurableSet.singleton j),
    P.preimage_binIndex_singleton, mul_comm]; rfl

/-- Conditional `if-then-else` form of `quantizedMinorant_apply`. -/
theorem quantizedMinorant_apply_ite {X : Type*} [MeasurableSpace X] {M : ℕ}
    (P : StatePartition X M) (ρ : Measure X) {A : Set X} (hA : MeasurableSet A)
    [DecidablePred (· ∈ A)] :
    quantizedMinorant P ρ A = ∑ j : Fin M, if P.reps j ∈ A then ρ (P.bins j) else 0 := by
  rw [quantizedMinorant_apply P ρ hA]
  exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : P.reps j ∈ A <;> simp [hj]

/-- **Minorization of quantized finite-state kernel**: if `Minorization T ρ ε`, then for every
`(i, j, u)`, `ENNReal.ofReal ε * ρ (P.bins j) ≤ quantizedKernel P π T (i, u) {j}`. -/
theorem Minorization.le_quantizedKernel_singleton {X U : Type*} [MeasurableSpace X]
    [MeasurableSpace U] {M : ℕ} (P : StatePartition X M) {π : Measure X} [IsFiniteMeasure π]
    {T : Kernel (X × U) X} {ρ : Measure X} {ε : ℝ} (h : Minorization T ρ ε)
    (hπ : ∀ i, 0 < π (P.bins i)) (i j : Fin M) (u : U) :
    ENNReal.ofReal ε * ρ (P.bins j) ≤ quantizedKernel P π T (i, u) {j} := by
  have : IsProbabilityMeasure (binCondMeasure P π i) := isProbabilityMeasure_binCondMeasure P (hπ i)
  have hmeas : Measurable fun z : X ↦ T (z, u) := T.measurable.comp measurable_prodMk_right
  rw [quantizedKernel_apply, Measure.map_apply P.measurable_binIndex (MeasurableSet.singleton j),
    P.preimage_binIndex_singleton, binAvgKernel_apply P T hπ i u,
    Measure.bind_apply (P.bins_measurable j) hmeas.aemeasurable]
  calc ENNReal.ofReal ε * ρ (P.bins j)
      = ∫⁻ _z, ENNReal.ofReal ε * ρ (P.bins j) ∂(binCondMeasure P π i) := by simp
    _ ≤ ∫⁻ z, T (z, u) (P.bins j) ∂(binCondMeasure P π i) :=
        lintegral_mono fun z ↦ h.minorize z u (P.bins j) (P.bins_measurable j)

/-- If a finite-state kernel `S` satisfies `ENNReal.ofReal ε' * ρ (P.bins j) ≤ S (i, u) {j}` for
all `i, j, u`, then `extIIKernel P S` satisfies `Minorization` with `(quantizedMinorant P ρ, ε')`.
-/
theorem minorization_extIIKernel_of_le_singleton {X U : Type*} [MeasurableSpace X]
    [MeasurableSpace U] {M : ℕ} (P : StatePartition X M)
    {S : Kernel (Fin M × U) (Fin M)} {ρ : Measure X} [IsProbabilityMeasure ρ] {ε' : ℝ}
    (hε' : 0 < ε') (hS : ∀ (i j : Fin M) (u : U), ENNReal.ofReal ε' * ρ (P.bins j) ≤ S (i, u) {j}) :
    Minorization (extIIKernel P S) (quantizedMinorant P ρ) ε' where
  rho_prob := inferInstance
  eps_pos := hε'
  minorize x u A hA := by
    rw [extIIKernel_apply_set P S x u hA, quantizedMinorant_apply P ρ hA, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← mul_assoc]; exact mul_le_mul_left (hS (P.binIndex x) j u) _

/-- **First claim of minorization discretization**:
if `T` satisfies `Minorization T ρ ε`, then `extIIKernel P (quantizedKernel P π T)` satisfies
`Minorization` with minorant `quantizedMinorant P ρ` and constant `ε`. -/
theorem Minorization.extIIKernel_quantizedKernel {X U : Type*} [MeasurableSpace X]
    [MeasurableSpace U] {M : ℕ} (P : StatePartition X M) {π : Measure X} [IsFiniteMeasure π]
    {T : Kernel (X × U) X} {ρ : Measure X} {ε : ℝ} (h : Minorization T ρ ε)
    (hπ : ∀ i, 0 < π (P.bins i)) :
    Minorization (extIIKernel P (quantizedKernel P π T)) (quantizedMinorant P ρ) ε := by
  have : IsProbabilityMeasure ρ := h.rho_prob
  exact minorization_extIIKernel_of_le_singleton P h.eps_pos (h.le_quantizedKernel_singleton P hπ)

/-- **Second claim of minorization discretization**:
for any probability measure `ρ` and partition `P` with bounded bins on a second-countable Borel
space, `W_1(ρ, quantizedMinorant P ρ) ≤ ENNReal.ofReal P.quantizationError`. -/
theorem wassersteinEDist_quantizedMinorant_le {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X] {M : ℕ}
    (P : StatePartition X M) (ρ : Measure X) [IsProbabilityMeasure ρ]
    (hbdd : ∀ i, Bornology.IsBounded (P.bins i)) :
    TauCeti.wassersteinEDist 1 ρ (quantizedMinorant P ρ) ≤ ENNReal.ofReal P.quantizationError := by
  rw [quantizedMinorant_def]; exact wassersteinEDist_map_quantizer_le (by fun_prop) P ρ hbdd

/-- **Minorization discretization**:
combining minorization preservation for `extIIKernel P (quantizedKernel P π T)` with the
Wasserstein-1 bound `W_1(ρ, τ^M) ≤ δ_M`. -/
theorem lemma_minorization_for_discretization {X U : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    [MeasurableSpace U] {M : ℕ} (P : StatePartition X M) {π : Measure X} [IsFiniteMeasure π]
    {T : Kernel (X × U) X} {ρ : Measure X} {ε : ℝ}
    (h : Minorization T ρ ε) (hbdd : ∀ i, Bornology.IsBounded (P.bins i))
    (hπ : ∀ i, 0 < π (P.bins i)) :
    Minorization (extIIKernel P (quantizedKernel P π T)) (quantizedMinorant P ρ) ε ∧
      TauCeti.wassersteinEDist 1 ρ (quantizedMinorant P ρ) ≤
        ENNReal.ofReal P.quantizationError := by
  have : IsProbabilityMeasure ρ := h.rho_prob
  exact ⟨h.extIIKernel_quantizedKernel P hπ, wassersteinEDist_quantizedMinorant_le P ρ hbdd⟩

end MinorizationDiscretization

/-! ### 6. Finite-State to Extended-State Value Function & Bellman Lifting -/

section ValueCorrespondence

variable {X U : Type*} [MeasurableSpace X] [MeasurableSpace U] {M : ℕ}

private lemma integral_comp_binIndex_of_map_eq (P : StatePartition X M)
    {K : Kernel (X × U) X} {S : Kernel (Fin M × U) (Fin M)}
    (hmap : ∀ x u, (K (x, u)).map P.binIndex = S (P.binIndex x, u))
    (v : Fin M → ℝ) (x : X) (u : U) :
    ∫ y, v (P.binIndex y) ∂(K (x, u)) = ∫ j, v j ∂(S (P.binIndex x, u)) := by
  rw [← hmap x u,
    integral_map P.measurable_binIndex.aemeasurable (measurable_of_finite v).aestronglyMeasurable]

/-- Integral of a piecewise-constant state function `v ∘ P.binIndex` against `extIIKernel P S`. -/
theorem integral_comp_binIndex_extIIKernel (P : StatePartition X M)
    (S : Kernel (Fin M × U) (Fin M)) (v : Fin M → ℝ) (x : X) (u : U) :
    ∫ y, v (P.binIndex y) ∂(extIIKernel P S (x, u)) = ∫ j, v j ∂(S (P.binIndex x, u)) :=
  integral_comp_binIndex_of_map_eq P (map_binIndex_extIIKernel P S) v x u

/-- Integral of a piecewise-constant state function `v ∘ P.binIndex` against `extIKernel P π T`
equals the integral of `v` against `quantizedKernel P π T`. -/
theorem integral_comp_binIndex_extIKernel (P : StatePartition X M) (π : Measure X)
    (T : Kernel (X × U) X) (v : Fin M → ℝ) (x : X) (u : U) :
    ∫ y, v (P.binIndex y) ∂(extIKernel P π T (x, u)) =
      ∫ j, v j ∂(quantizedKernel P π T (P.binIndex x, u)) :=
  integral_comp_binIndex_of_map_eq P (map_binIndex_extIKernel P π T) v x u

private lemma iterate_policyStepOp_comp_of_map_eq (P : StatePartition X M)
    {K : Kernel (X × U) X} {S : Kernel (Fin M × U) (Fin M)}
    (hmap : ∀ x u, (K (x, u)).map P.binIndex = S (P.binIndex x, u))
    (g : Fin M → U) (v : Fin M → ℝ) (t : ℕ) (x : X) :
    (policyStepOp K (extIPolicy P g))^[t] (v ∘ P.binIndex) x =
      (policyStepOp S g)^[t] v (P.binIndex x) := by
  induction t generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hstep :
        policyStepOp K (extIPolicy P g) (v ∘ P.binIndex) = (policyStepOp S g v) ∘ P.binIndex :=
      funext fun y ↦ by
        rw [policyStepOp_apply, Function.comp_apply, policyStepOp_apply, extIPolicy_apply]
        exact integral_comp_binIndex_of_map_eq P hmap v y (g (P.binIndex y))
    rw [hstep]; exact ih (policyStepOp S g v)

/-- One-step policy operator compatibility between `extIIKernel P S` and `S`. -/
theorem policyStepOp_extIIKernel_comp (P : StatePartition X M)
    (S : Kernel (Fin M × U) (Fin M)) (g : Fin M → U) (v : Fin M → ℝ) (x : X) :
    policyStepOp (extIIKernel P S) (extIPolicy P g) (v ∘ P.binIndex) x =
      policyStepOp S g v (P.binIndex x) :=
  iterate_policyStepOp_comp_of_map_eq P (map_binIndex_extIIKernel P S) g v 1 x

/-- One-step policy operator compatibility between `extIKernel P π T` and `quantizedKernel P π T`.
-/
theorem policyStepOp_extIKernel_comp (P : StatePartition X M) (π : Measure X)
    (T : Kernel (X × U) X) (g : Fin M → U) (v : Fin M → ℝ) (x : X) :
    policyStepOp (extIKernel P π T) (extIPolicy P g) (v ∘ P.binIndex) x =
      policyStepOp (quantizedKernel P π T) g v (P.binIndex x) :=
  iterate_policyStepOp_comp_of_map_eq P (map_binIndex_extIKernel P π T) g v 1 x

private lemma discountedValue_ext_eq_of_map_eq (P : StatePartition X M)
    {cFin : Fin M × U → ℝ} {K : Kernel (X × U) X} [IsMarkovKernel K]
    {S : Kernel (Fin M × U) (Fin M)} [IsMarkovKernel S]
    (hmap : ∀ x u, (K (x, u)).map P.binIndex = S (P.binIndex x, u))
    (β : ℝ) (g : Fin M → U) (hc : Measurable cFin) (hbdd : ∃ B : ℝ, ∀ q, |cFin q| ≤ B) (x : X) :
    discountedValue (extICost P cFin) K β
        (stationaryPolicy (extIPolicy P g) (measurable_extIPolicy P g)) x =
      discountedValue cFin S β (stationaryPolicy g (measurable_of_finite g)) (P.binIndex x) := by
  obtain ⟨B, hB⟩ := hbdd
  rw [discountedValue_stationary_eq_tsum _ _ β (measurable_extIPolicy P g) x
      (measurable_extICost P hc) ⟨B, fun _ ↦ hB _⟩,
    discountedValue_stationary_eq_tsum _ _ β (measurable_of_finite g) (P.binIndex x) hc ⟨B, hB⟩]
  congr 1; funext t; congr 1
  have hcost : (fun y : X ↦ extICost P cFin (y, extIPolicy P g y)) =
      (fun i : Fin M ↦ cFin (i, g i)) ∘ P.binIndex := by funext y; simp
  rw [hcost]; exact iterate_policyStepOp_comp_of_map_eq P hmap g (fun i ↦ cFin (i, g i)) t x

private lemma averageValue_ext_eq_of_map_eq (P : StatePartition X M)
    {cFin : Fin M × U → ℝ} {K : Kernel (X × U) X} [IsMarkovKernel K]
    {S : Kernel (Fin M × U) (Fin M)} [IsMarkovKernel S]
    (hmap : ∀ x u, (K (x, u)).map P.binIndex = S (P.binIndex x, u))
    (g : Fin M → U) (hc : Measurable cFin) (hbdd : ∃ B : ℝ, ∀ q, |cFin q| ≤ B) (x : X) :
    averageValue (extICost P cFin) K
        (stationaryPolicy (extIPolicy P g) (measurable_extIPolicy P g)) x =
      averageValue cFin S (stationaryPolicy g (measurable_of_finite g)) (P.binIndex x) := by
  obtain ⟨B, hB⟩ := hbdd
  rw [averageValue_def, averageValue_def]; congr 1; funext N; congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [integral_trajMeasure_stationary_eq_iterate _ (measurable_extIPolicy P g) x t
      (measurable_extICost P hc) ⟨B, fun _ ↦ hB _⟩,
    integral_trajMeasure_stationary_eq_iterate _ (measurable_of_finite g) (P.binIndex x) t
      hc ⟨B, hB⟩]
  have hcost : (fun y : X ↦ extICost P cFin (y, extIPolicy P g y)) =
      (fun i : Fin M ↦ cFin (i, g i)) ∘ P.binIndex := by funext y; simp
  rw [hcost]; exact iterate_policyStepOp_comp_of_map_eq P hmap g (fun i ↦ cFin (i, g i)) t x

/-- Stationary discounted value function correspondence for Extension II:
`J_β(extICost P cFin, extIIKernel P S, extIPolicy P g)(x) = J_β(cFin, S, g)(P.binIndex x)`. -/
theorem discountedValue_extIIKernel_eq (P : StatePartition X M)
    (cFin : Fin M × U → ℝ) (S : Kernel (Fin M × U) (Fin M)) [IsMarkovKernel S]
    (β : ℝ) (g : Fin M → U) (hc : Measurable cFin) (hbdd : ∃ B : ℝ, ∀ q, |cFin q| ≤ B) (x : X) :
    discountedValue (extICost P cFin) (extIIKernel P S) β
        (stationaryPolicy (extIPolicy P g) (measurable_extIPolicy P g)) x =
      discountedValue cFin S β (stationaryPolicy g (measurable_of_finite g)) (P.binIndex x) :=
  discountedValue_ext_eq_of_map_eq P (map_binIndex_extIIKernel P S) β g hc hbdd x

/-- Stationary average value function correspondence for Extension II:
`J_∞(extICost P cFin, extIIKernel P S, extIPolicy P g)(x) = J_∞(cFin, S, g)(P.binIndex x)`. -/
theorem averageValue_extIIKernel_eq (P : StatePartition X M)
    (cFin : Fin M × U → ℝ) (S : Kernel (Fin M × U) (Fin M)) [IsMarkovKernel S]
    (g : Fin M → U) (hc : Measurable cFin) (hbdd : ∃ B : ℝ, ∀ q, |cFin q| ≤ B) (x : X) :
    averageValue (extICost P cFin) (extIIKernel P S)
        (stationaryPolicy (extIPolicy P g) (measurable_extIPolicy P g)) x =
      averageValue cFin S (stationaryPolicy g (measurable_of_finite g)) (P.binIndex x) :=
  averageValue_ext_eq_of_map_eq P (map_binIndex_extIIKernel P S) g hc hbdd x

/-- Stationary discounted value function correspondence for Extension I:
`J_β(extICost P cFin, extIKernel P π T, extIPolicy P g)(x) =
  J_β(cFin, quantizedKernel P π T, g)(P.binIndex x)`. -/
theorem discountedValue_extIKernel_eq (P : StatePartition X M) (π : Measure X)
    (cFin : Fin M × U → ℝ) (T : Kernel (X × U) X)
    [IsMarkovKernel (extIKernel P π T)] [IsMarkovKernel (quantizedKernel P π T)]
    (β : ℝ) (g : Fin M → U) (hc : Measurable cFin) (hbdd : ∃ B : ℝ, ∀ q, |cFin q| ≤ B) (x : X) :
    discountedValue (extICost P cFin) (extIKernel P π T) β
        (stationaryPolicy (extIPolicy P g) (measurable_extIPolicy P g)) x =
      discountedValue cFin (quantizedKernel P π T) β
        (stationaryPolicy g (measurable_of_finite g)) (P.binIndex x) :=
  discountedValue_ext_eq_of_map_eq P (map_binIndex_extIKernel P π T) β g hc hbdd x

/-- Stationary average value function correspondence for Extension I:
`J_∞(extICost P cFin, extIKernel P π T, extIPolicy P g)(x) =
  J_∞(cFin, quantizedKernel P π T, g)(P.binIndex x)`. -/
theorem averageValue_extIKernel_eq (P : StatePartition X M) (π : Measure X)
    (cFin : Fin M × U → ℝ) (T : Kernel (X × U) X)
    [IsMarkovKernel (extIKernel P π T)] [IsMarkovKernel (quantizedKernel P π T)]
    (g : Fin M → U) (hc : Measurable cFin) (hbdd : ∃ B : ℝ, ∀ q, |cFin q| ≤ B) (x : X) :
    averageValue (extICost P cFin) (extIKernel P π T)
        (stationaryPolicy (extIPolicy P g) (measurable_extIPolicy P g)) x =
      averageValue cFin (quantizedKernel P π T)
        (stationaryPolicy g (measurable_of_finite g)) (P.binIndex x) :=
  averageValue_ext_eq_of_map_eq P (map_binIndex_extIKernel P π T) g hc hbdd x

/-- Affine Bellman optimality system `(α, β, v, g)` for cost `c` and transition kernel `K`:
`α + v s ≤ c (s, u) + β * ∫ s', v s' ∂(K (s, u))` with equality at `u = g s`. -/
def IsAffineBellmanSol {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (c : S × A → ℝ) (K : Kernel (S × A) S) (α β : ℝ) (v : S → ℝ) (g : S → A) : Prop :=
  (∀ (s : S) (u : A), α + v s ≤ c (s, u) + β * ∫ s', v s' ∂(K (s, u))) ∧
    (∀ s : S, α + v s = c (s, g s) + β * ∫ s', v s' ∂(K (s, g s)))

private lemma bellman_lift_of_map_eq (P : StatePartition X M)
    {cFin : Fin M × U → ℝ} {K : Kernel (X × U) X} {S : Kernel (Fin M × U) (Fin M)}
    (hmap : ∀ x u, (K (x, u)).map P.binIndex = S (P.binIndex x, u))
    {α β : ℝ} {v : Fin M → ℝ} {g : Fin M → U} (hsol : IsAffineBellmanSol cFin S α β v g) :
    Measurable (v ∘ P.binIndex) ∧ (∃ B : ℝ, ∀ x : X, |(v ∘ P.binIndex) x| ≤ B) ∧
      IsAffineBellmanSol (extICost P cFin) K α β (v ∘ P.binIndex) (extIPolicy P g) := by
  obtain ⟨B, hB⟩ := (Set.finite_range fun i : Fin M ↦ |v i|).bddAbove
  refine ⟨(measurable_of_finite v).comp P.measurable_binIndex, ⟨B, fun x ↦ hB ⟨P.binIndex x, rfl⟩⟩,
    ⟨fun x u ↦ ?_, fun x ↦ ?_⟩⟩
  · dsimp only [Function.comp_apply]
    rw [extICost_apply, integral_comp_binIndex_of_map_eq P hmap]; exact hsol.1 (P.binIndex x) u
  · dsimp only [Function.comp_apply]
    rw [extICost_apply, extIPolicy_apply, integral_comp_binIndex_of_map_eq P hmap]
    exact hsol.2 (P.binIndex x)

/-- **DCOE Bellman lifting for Extension II**: lifting a finite-state DCOE solution `(v, g)` on
`(cFin, S)` to `(v ∘ P.binIndex, extIPolicy P g)` on `(extICost P cFin, extIIKernel P S)`. -/
theorem dcoe_extIIKernel_of_fin (P : StatePartition X M)
    {cFin : Fin M × U → ℝ} {S : Kernel (Fin M × U) (Fin M)} {β : ℝ}
    {v : Fin M → ℝ} {g : Fin M → U} (hsol : IsAffineBellmanSol cFin S 0 β v g) :
    Measurable (v ∘ P.binIndex) ∧ (∃ B : ℝ, ∀ x : X, |(v ∘ P.binIndex) x| ≤ B) ∧
      IsAffineBellmanSol (extICost P cFin) (extIIKernel P S) 0 β (v ∘ P.binIndex)
        (extIPolicy P g) := bellman_lift_of_map_eq P (map_binIndex_extIIKernel P S) hsol

/-- **DCOE Bellman lifting for Extension I**: lifting a finite-state DCOE solution `(v, g)` on
`(cFin, quantizedKernel P π T)` to `(v ∘ P.binIndex, extIPolicy P g)`. -/
theorem dcoe_extIKernel_of_fin (P : StatePartition X M) (π : Measure X)
    {cFin : Fin M × U → ℝ} {T : Kernel (X × U) X} {β : ℝ} {v : Fin M → ℝ} {g : Fin M → U}
    (hsol : IsAffineBellmanSol cFin (quantizedKernel P π T) 0 β v g) :
    Measurable (v ∘ P.binIndex) ∧ (∃ B : ℝ, ∀ x : X, |(v ∘ P.binIndex) x| ≤ B) ∧
      IsAffineBellmanSol (extICost P cFin) (extIKernel P π T) 0 β (v ∘ P.binIndex)
        (extIPolicy P g) := bellman_lift_of_map_eq P (map_binIndex_extIKernel P π T) hsol

/-- **ACOE Bellman lifting for Extension II**: lifting a finite-state ACOE solution `(gStar, h, γ)`
on `(cFin, S)` to `(gStar, h ∘ P.binIndex, extIPolicy P γ)` on `(extICost P cFin, extIIKernel P S)`.
-/
theorem acoe_extIIKernel_of_fin (P : StatePartition X M)
    {cFin : Fin M × U → ℝ} {S : Kernel (Fin M × U) (Fin M)}
    {gStar : ℝ} {h : Fin M → ℝ} {γ : Fin M → U} (hsol : IsAffineBellmanSol cFin S gStar 1 h γ) :
    Measurable (h ∘ P.binIndex) ∧ (∃ B : ℝ, ∀ x : X, |(h ∘ P.binIndex) x| ≤ B) ∧
      IsAffineBellmanSol (extICost P cFin) (extIIKernel P S) gStar 1 (h ∘ P.binIndex)
        (extIPolicy P γ) := bellman_lift_of_map_eq P (map_binIndex_extIIKernel P S) hsol

/-- **ACOE Bellman lifting for Extension I**: lifting a finite-state ACOE solution `(gStar, h, γ)`
on `(cFin, quantizedKernel P π T)` to `(gStar, h ∘ P.binIndex, extIPolicy P γ)`. -/
theorem acoe_extIKernel_of_fin (P : StatePartition X M) (π : Measure X)
    {cFin : Fin M × U → ℝ} {T : Kernel (X × U) X} {gStar : ℝ} {h : Fin M → ℝ} {γ : Fin M → U}
    (hsol : IsAffineBellmanSol cFin (quantizedKernel P π T) gStar 1 h γ) :
    Measurable (h ∘ P.binIndex) ∧ (∃ B : ℝ, ∀ x : X, |(h ∘ P.binIndex) x| ≤ B) ∧
      IsAffineBellmanSol (extICost P cFin) (extIKernel P π T) gStar 1 (h ∘ P.binIndex)
        (extIPolicy P γ) := bellman_lift_of_map_eq P (map_binIndex_extIKernel P π T) hsol

end ValueCorrespondence

end Papers.arxiv_2410_14116
