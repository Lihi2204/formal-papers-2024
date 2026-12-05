module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesse Friedbaum, Sudarshan Adiga, Ravi
   Tandon, "Trustworthy Actionable Perturbations", arXiv:2405.11195 (v1),
   https://arxiv.org/abs/2405.11195v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2405_11195.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope

/-!
# KKT Optimality and Closed-Form Statistical Target Distance

Pairwise disjointness and exhaustiveness of the four-region probability-simplex partition, KKT
Lagrangian and proportional-allocation optimality analysis, and exact closed-form characterization
of the Csiszár $f$-divergence target distance $d_{\mathcal{Y}}(y, T)$ across all points of
`Convexity.StdSimplex ℝ ι` (including boundary faces).

## Main declarations

- `Papers.arxiv_2405_11195.disjoint_regionA_regionB`,
  `Papers.arxiv_2405_11195.disjoint_regionA_regionC`,
  `Papers.arxiv_2405_11195.disjoint_regionA_regionD`,
  `Papers.arxiv_2405_11195.disjoint_regionB_regionC`,
  `Papers.arxiv_2405_11195.disjoint_regionB_regionD`,
  `Papers.arxiv_2405_11195.disjoint_regionC_regionD`,
  `Papers.arxiv_2405_11195.regionA_union_B_union_C_union_D`: four-region partition properties.
- `Papers.arxiv_2405_11195.closedFormDist_of_mem_regionC`,
  `Papers.arxiv_2405_11195.closedFormDist_of_mem_regionD`,
  `Papers.arxiv_2405_11195.neutralMass_pos_of_mem_regionD`: branch formulas and Region $D$ bounds.
- `Papers.arxiv_2405_11195.kktLagrangian`, `Papers.arxiv_2405_11195.kktAuxFunc`,
  `Papers.arxiv_2405_11195.monotoneOn_kktAuxFunc_Ioi`,
  `Papers.arxiv_2405_11195.proportionalAlloc`, `Papers.arxiv_2405_11195.kktLambda`,
  `Papers.arxiv_2405_11195.kktMu1`, `Papers.arxiv_2405_11195.kktMu2`,
  `Papers.arxiv_2405_11195.kkt_dual_feasibility_of_le`,
  `Papers.arxiv_2405_11195.kkt_case1_regionB`,
  `Papers.arxiv_2405_11195.kkt_case2_regionC`, `Papers.arxiv_2405_11195.kkt_case3_regionD`:
  KKT Lagrangian, stationarity, dual feasibility, and three-case proportional allocations.
- `Papers.arxiv_2405_11195.closedFormDist_nonneg`,
  `Papers.arxiv_2405_11195.ofReal_closedFormDist_le_pmfFDiv`,
  `Papers.arxiv_2405_11195.exists_minimizer_closedFormDist`,
  `Papers.arxiv_2405_11195.targetDistance_eq_ofReal_closedFormDist`,
  `Papers.arxiv_2405_11195.realTargetDistance_eq_closedFormDist`,
  `Papers.arxiv_2405_11195.exists_minimizer_targetDistance`: exact closed-form target distance.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2405.11195v1`):
- Section 2, Figure `\label{img:probability_partitions}`, Theorem `\label{theorem_closedform}`,
  and Equation `\label{closed_form}`: `regionA_union_B_union_C_union_D`,
  `closedFormDist_of_mem_regionC`, `closedFormDist_of_mem_regionD`,
  `targetDistance_eq_ofReal_closedFormDist`, `realTargetDistance_eq_closedFormDist`,
  `exists_minimizer_targetDistance`.
- Appendix `\label{APP:stat_dist}`, Equations `\label{prob_dist}`, and Figure `\label{img:cases}`:
  `kktLagrangian`, `kktAuxFunc`, `monotoneOn_kktAuxFunc_Ioi`, `proportionalAlloc`,
  `kkt_wanted_grad`, `kkt_unwanted_grad`, `kkt_neutral_grad`, `kkt_dual_feasibility_of_le`,
  `kkt_dual_feasibility_iff`, `kkt_case1_regionB`, `kkt_case2_regionC`, `kkt_case3_regionD`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Convexity Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2405_11195

/-! ### 1. Four-Region Partition, Branch Formulas, and Region D Mass Bounds -/

section RegionPartition

variable {ι : Type*}

/-- Regions $A$ and $B$ are disjoint for any threshold parameters `p` and `q`. -/
theorem disjoint_regionA_regionB (W U : Finset ι) (p q : ℝ) :
    Disjoint (regionA W U p q) (regionB W U p q) :=
  Set.disjoint_left.mpr fun _ hA hB ↦ not_lt_of_ge (mem_regionA_iff.mp hA).1
    (mem_regionB_iff.mp hB).1

/-- Regions $A$ and $C$ are disjoint for any threshold parameters `p` and `q`. -/
theorem disjoint_regionA_regionC (W U : Finset ι) (p q : ℝ) :
    Disjoint (regionA W U p q) (regionC W U p q) :=
  Set.disjoint_left.mpr fun _ hA hC ↦ not_lt_of_ge (mem_regionA_iff.mp hA).2
    (mem_regionC_iff.mp hC).1

/-- Regions $B$ and $D$ are disjoint for any threshold parameters `p` and `q`. -/
theorem disjoint_regionB_regionD (W U : Finset ι) (p q : ℝ) :
    Disjoint (regionB W U p q) (regionD W U p q) :=
  Set.disjoint_left.mpr fun _ hB hD ↦ not_lt_of_ge (mem_regionB_iff.mp hB).2
    (mem_regionD_iff.mp hD).1

/-- Regions $C$ and $D$ are disjoint for any threshold parameters `p` and `q`. -/
theorem disjoint_regionC_regionD (W U : Finset ι) (p q : ℝ) :
    Disjoint (regionC W U p q) (regionD W U p q) :=
  Set.disjoint_left.mpr fun _ hC hD ↦ not_lt_of_ge (mem_regionC_iff.mp hC).2
    (mem_regionD_iff.mp hD).2

private lemma not_regionA_and_D_2D {p q sw su : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (hA2 : su ≤ q) (hD1 : (1 - sw) * (q / (1 - p)) < su)
    (hD2 : sw < (1 - su) * (p / (1 - q))) : False := by
  have h1 : (1 - sw) * q < su * (1 - p) :=
    (div_lt_iff₀ (by linarith)).mp (by simpa [mul_div_assoc] using hD1)
  have h2 : sw * (1 - q) < (1 - su) * p :=
    (lt_div_iff₀ (by linarith)).mp (by simpa [mul_div_assoc] using hD2)
  have hα : 0 < sw - p := by nlinarith [hA2]
  nlinarith [hA2]

private lemma not_regionB_and_C_2D {p q sw su : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (hB2 : su ≤ (1 - sw) * (q / (1 - p))) (hC1 : q < su)
    (hC2 : (1 - su) * (p / (1 - q)) ≤ sw) : False := by
  have h1 : su * (1 - p) ≤ (1 - sw) * q :=
    (le_div_iff₀ (by linarith)).mp (by simpa [mul_div_assoc] using hB2)
  have h2 : (1 - su) * p ≤ sw * (1 - q) :=
    (div_le_iff₀ (by linarith)).mp (by simpa [mul_div_assoc] using hC2)
  nlinarith [hC1]

/-- Regions $A$ and $D$ are disjoint whenever `0 < p`, `0 < q`, and `p + q < 1`. -/
theorem disjoint_regionA_regionD (W U : Finset ι) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) :
    Disjoint (regionA W U p q) (regionD W U p q) :=
  Set.disjoint_left.mpr fun _ hA hD ↦ not_regionA_and_D_2D hp0 hq0 hpq
    (mem_regionA_iff.mp hA).2 (mem_regionD_iff.mp hD).1 (mem_regionD_iff.mp hD).2

/-- Regions $B$ and $C$ are disjoint whenever `0 < p`, `0 < q`, and `p + q < 1`. -/
theorem disjoint_regionB_regionC (W U : Finset ι) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) :
    Disjoint (regionB W U p q) (regionC W U p q) :=
  Set.disjoint_left.mpr fun _ hB hC ↦ not_regionB_and_C_2D hp0 hq0 hpq
    (mem_regionB_iff.mp hB).2 (mem_regionC_iff.mp hC).1 (mem_regionC_iff.mp hC).2

/-- The four regions `regionA`, `regionB`, `regionC`, and `regionD` cover `ι → ℝ` whenever
`p < 1` and `0 < q`. -/
theorem regionA_union_B_union_C_union_D (W U : Finset ι) {p q : ℝ} (hp1 : p < 1) (hq0 : 0 < q) :
    regionA W U p q ∪ regionB W U p q ∪ regionC W U p q ∪ regionD W U p q = Set.univ := by
  ext y; simp only [Set.mem_union, Set.mem_univ, iff_true]
  by_cases hA : y ∈ regionA W U p q; · exact Or.inl (Or.inl (Or.inl hA))
  by_cases hB : y ∈ regionB W U p q; · exact Or.inl (Or.inl (Or.inr hB))
  by_cases hC : y ∈ regionC W U p q; · exact Or.inl (Or.inr hC)
  refine Or.inr ?_
  rw [mem_regionA_iff] at hA; rw [mem_regionB_iff] at hB
  rw [mem_regionC_iff] at hC; rw [mem_regionD_iff]
  have hp1' : 0 < 1 - p := sub_pos.mpr hp1
  rcases lt_or_ge (classMass W y) p with hsw | hsw
  · refine ⟨not_le.mp fun hle ↦ hB ⟨hsw, hle⟩, not_le.mp fun hle ↦ ?_⟩
    have hsu_le_q : classMass U y ≤ q := not_lt.mp fun hgt ↦ hC ⟨hgt, hle⟩
    have hq_lt : q < (1 - classMass W y) * (q / (1 - p)) := by
      simpa [div_mul_eq_mul_div, mul_div_assoc] using
        mul_lt_mul_of_pos_right ((one_lt_div hp1').mpr (by linarith)) hq0
    linarith [not_le.mp fun hle' ↦ hB ⟨hsw, hle'⟩]
  · have hsu_gt_q : q < classMass U y := not_le.mp fun hle ↦ hA ⟨hsw, hle⟩
    refine ⟨?_, not_le.mp fun hle ↦ hC ⟨hsu_gt_q, hle⟩⟩
    calc (1 - classMass W y) * (q / (1 - p))
        ≤ (1 - p) * (q / (1 - p)) := mul_le_mul_of_nonneg_right (by linarith) (div_pos hq0 hp1').le
      _ = q := mul_div_cancel₀ q hp1'.ne'
      _ < classMass U y := hsu_gt_q

/-- Evaluation of `closedForm2D` in the two-coordinate Region $C$ domain. -/
theorem closedForm2D_of_regionC (f : ℝ → ℝ) {p q sw su : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (hsu : q < su) (hsw : (1 - su) * (p / (1 - q)) ≤ sw) :
    closedForm2D f p q sw su = q * f (su / q) + (1 - q) * f ((1 - su) / (1 - q)) := by
  have hnotA : ¬ (p ≤ sw ∧ su ≤ q) := fun h ↦ not_lt_of_ge h.2 hsu
  have hnotB : ¬ (sw < p ∧ su ≤ (1 - sw) * (q / (1 - p))) :=
    fun h ↦ not_regionB_and_C_2D hp0 hq0 hpq h.2 hsu hsw
  have hC : q < su ∧ (1 - su) * (p / (1 - q)) ≤ sw := ⟨hsu, hsw⟩
  rw [closedForm2D_def]; split_ifs; rfl

/-- Evaluation of `closedForm2D` in the two-coordinate Region $D$ domain. -/
theorem closedForm2D_of_regionD (f : ℝ → ℝ) {p q sw su : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (hD1 : (1 - sw) * (q / (1 - p)) < su) (hD2 : sw < (1 - su) * (p / (1 - q))) :
    closedForm2D f p q sw su =
      p * f (sw / p) + q * f (su / q) + (1 - p - q) * f ((1 - sw - su) / (1 - p - q)) := by
  have hnotA : ¬ (p ≤ sw ∧ su ≤ q) := fun h ↦ not_regionA_and_D_2D hp0 hq0 hpq h.2 hD1 hD2
  have hnotB : ¬ (sw < p ∧ su ≤ (1 - sw) * (q / (1 - p))) := fun h ↦ not_lt_of_ge h.2 hD1
  have hnotC : ¬ (q < su ∧ (1 - su) * (p / (1 - q)) ≤ sw) := fun h ↦ not_lt_of_ge h.2 hD2
  rw [closedForm2D_def]; split_ifs; rfl

/-- Branch characterization of `closedFormDist` on `regionC W U p q`. -/
theorem closedFormDist_of_mem_regionC (f : ℝ → ℝ) {W U : Finset ι} {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) {y : ι → ℝ} (hy : y ∈ regionC W U p q) :
    closedFormDist f W U p q y =
      q * f (classMass U y / q) + (1 - q) * f ((1 - classMass U y) / (1 - q)) := by
  rw [mem_regionC_iff] at hy; rw [closedFormDist_def]
  exact closedForm2D_of_regionC f hp0 hq0 hpq hy.1 hy.2

/-- Branch characterization of `closedFormDist` on `regionD W U p q`. -/
theorem closedFormDist_of_mem_regionD (f : ℝ → ℝ) {W U : Finset ι} {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) {y : ι → ℝ} (hy : y ∈ regionD W U p q) :
    closedFormDist f W U p q y =
      p * f (classMass W y / p) + q * f (classMass U y / q) +
        (1 - p - q) * f ((1 - classMass W y - classMass U y) / (1 - p - q)) := by
  rw [mem_regionD_iff] at hy; rw [closedFormDist_def]
  exact closedForm2D_of_regionD f hp0 hq0 hpq hy.1 hy.2

/-- In Region $D$, $\mathcal{S}_{\mathcal{W}}(y) / p <
(1 - \mathcal{S}_{\mathcal{W}}(y) - \mathcal{S}_{\mathcal{U}}(y)) / (1 - p - q)$. -/
theorem regionD_desirable_ratio_lt {W U : Finset ι} {p q : ℝ}
    (hp0 : 0 < p) (hq1 : q < 1) (hpq : p + q < 1) {y : ι → ℝ} (hy : y ∈ regionD W U p q) :
    classMass W y / p < (1 - classMass W y - classMass U y) / (1 - p - q) := by
  have h2 : classMass W y * (1 - q) < (1 - classMass U y) * p :=
    (lt_div_iff₀ (sub_pos.mpr hq1)).mp (by simpa [mul_div_assoc] using (mem_regionD_iff.mp hy).2)
  rw [div_lt_div_iff₀ hp0 (by linarith)]; linarith

/-- In Region $D$, $(1 - \mathcal{S}_{\mathcal{W}}(y) - \mathcal{S}_{\mathcal{U}}(y)) /
(1 - p - q) < \mathcal{S}_{\mathcal{U}}(y) / q$. -/
theorem regionD_neutral_ratio_lt_undesirable {W U : Finset ι} {p q : ℝ}
    (hp1 : p < 1) (hq0 : 0 < q) (hpq : p + q < 1) {y : ι → ℝ} (hy : y ∈ regionD W U p q) :
    (1 - classMass W y - classMass U y) / (1 - p - q) < classMass U y / q := by
  have h1 : (1 - classMass W y) * q < classMass U y * (1 - p) :=
    (div_lt_iff₀ (sub_pos.mpr hp1)).mp (by simpa [mul_div_assoc] using (mem_regionD_iff.mp hy).1)
  rw [div_lt_div_iff₀ (by linarith) hq0]; linarith

/-- Strict positivity of undesirable class mass $\mathcal{S}_{\mathcal{U}}(y)$ in Region $D$. -/
theorem classMass_undesirable_pos_of_mem_regionD [Finite ι] {W U : Finset ι} {p q : ℝ}
    (hq0 : 0 < q) (hp1 : p < 1) {y : StdSimplex ℝ ι}
    (hy : (y.weights : ι → ℝ) ∈ regionD W U p q) :
    0 < classMass U y.weights :=
  (mul_nonneg (sub_nonneg.mpr (classMass_le_one_of_simplex W y))
    (div_pos hq0 (sub_pos.mpr hp1)).le).trans_lt (mem_regionD_iff.mp hy).1

/-- Strict positivity of $1 - \mathcal{S}_{\mathcal{W}}(y) - \mathcal{S}_{\mathcal{U}}(y)$ on
`Convexity.StdSimplex ℝ ι` in Region $D$. -/
theorem sub_classMass_pos_of_mem_regionD {W U : Finset ι} {p q : ℝ}
    (hp0 : 0 < p) (hq1 : q < 1) (hpq : p + q < 1) {y : StdSimplex ℝ ι}
    (hy : (y.weights : ι → ℝ) ∈ regionD W U p q) :
    0 < 1 - classMass W y.weights - classMass U y.weights := by
  have hy2 := (mem_regionD_iff.mp hy).2
  have hsw0 := classMass_nonneg_of_simplex W y
  have hq1' : 0 < 1 - q := sub_pos.mpr hq1
  have h1su : 0 < 1 - classMass U y.weights := by
    by_contra hnp
    linarith [hy2, mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hnp) (div_pos hp0 hq1').le]
  linarith [hy2, show (1 - classMass U y.weights) * (p / (1 - q)) < 1 - classMass U y.weights by
    simpa using mul_lt_mul_of_pos_left ((div_lt_one hq1').mpr (by linarith)) h1su]

/-- Any probability-simplex point in Region $D$ for disjoint `W` and `U` has strictly positive
neutral class mass $\mathcal{S}_{\mathcal{N}}(y) > 0$. -/
theorem neutralMass_pos_of_mem_regionD [Fintype ι] {W U : Finset ι}
    (hWU : ∀ i, i ∈ W → i ∈ U → False) {p q : ℝ}
    (hp0 : 0 < p) (hq1 : q < 1) (hpq : p + q < 1) {y : StdSimplex ℝ ι}
    (hy : (y.weights : ι → ℝ) ∈ regionD W U p q) :
    0 < neutralMass W U y.weights := by
  linarith [simplex_mass_partition hWU y, sub_classMass_pos_of_mem_regionD hp0 hq1 hpq hy]

/-- Nonemptiness of `neutralClasses W U` whenever Region $D$ intersects `Convexity.StdSimplex ℝ ι`
for disjoint `W` and `U`. -/
theorem neutralClasses_nonempty_of_mem_regionD [Fintype ι] {W U : Finset ι}
    (hWU : ∀ i, i ∈ W → i ∈ U → False) {p q : ℝ}
    (hp0 : 0 < p) (hq1 : q < 1) (hpq : p + q < 1) {y : StdSimplex ℝ ι}
    (hy : (y.weights : ι → ℝ) ∈ regionD W U p q) :
    (neutralClasses W U).Nonempty := by
  have hpos := neutralMass_pos_of_mem_regionD hWU hp0 hq1 hpq hy
  rw [neutralMass_def, classMass_def] at hpos
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hpos
  exact lt_irrefl 0 hpos

end RegionPartition

/-! ### 2. KKT Lagrangian, Auxiliary Function, and Proportional Allocation -/

section KKTAnalysis

/-- KKT Lagrangian $\mathcal{L}(z) = \sum_i z_i f(y_i / z_i) + \lambda \sum_i z_i +
\mu_1 (p - \mathcal{S}_{\mathcal{W}}(z)) + \mu_2 (\mathcal{S}_{\mathcal{U}}(z) - q)$. -/
def kktLagrangian {ι : Type*} [Fintype ι] (f : ℝ → ℝ) (W U : Finset ι) (p q : ℝ)
    (y : ι → ℝ) (lam μ₁ μ₂ : ℝ) (z : ι → ℝ) : ℝ :=
  (∑ i : ι, z i * f (y i / z i)) + lam * (∑ i : ι, z i) +
    μ₁ * (p - classMass W z) + μ₂ * (classMass U z - q)

theorem kktLagrangian_def {ι : Type*} [Fintype ι] (f : ℝ → ℝ) (W U : Finset ι) (p q : ℝ)
    (y : ι → ℝ) (lam μ₁ μ₂ : ℝ) (z : ι → ℝ) :
    kktLagrangian f W U p q y lam μ₁ μ₂ z =
      (∑ i : ι, z i * f (y i / z i)) + lam * (∑ i : ι, z i) +
        μ₁ * (p - classMass W z) + μ₂ * (classMass U z - q) := by rfl

/-- Auxiliary KKT dual function $h(x) = x f'(x) - f(x)$ characterizing dual feasibility. -/
def kktAuxFunc (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  x * deriv f x - f x

theorem kktAuxFunc_def (f : ℝ → ℝ) (x : ℝ) :
    kktAuxFunc f x = x * deriv f x - f x := by rfl

/-- When `f` and `deriv f` are differentiable at `x`, `kktAuxFunc f` has derivative
$h'(x) = x f''(x)$ at `x`. -/
theorem hasDerivAt_kktAuxFunc {f : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hf' : DifferentiableAt ℝ (deriv f) x) :
    HasDerivAt (kktAuxFunc f) (x * deriv (deriv f) x) x := by
  unfold kktAuxFunc
  convert ((hasDerivAt_id' x).fun_mul hf'.hasDerivAt).fun_sub hf.hasDerivAt using 1; ring

/-- Derivative formula `deriv (kktAuxFunc f) x = x * deriv (deriv f) x`. -/
theorem deriv_kktAuxFunc {f : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hf' : DifferentiableAt ℝ (deriv f) x) :
    deriv (kktAuxFunc f) x = x * deriv (deriv f) x :=
  (hasDerivAt_kktAuxFunc hf hf').deriv

/-- Monotonicity of $h(x) = x f'(x) - f(x)$ on $(0, \infty)$ for any convex differentiable
generator $f$ on $(0, \infty)$. -/
theorem monotoneOn_kktAuxFunc_Ioi {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ioi 0) f) (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0)) :
    MonotoneOn (kktAuxFunc f) (Set.Ioi 0) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with rfl | hlt; · exact le_rfl
  have hd : ∀ x ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ f x :=
    fun x hx ↦ (hf_diff x hx).differentiableAt (Ioi_mem_nhds hx)
  have hsl := hf_cvx.slope_le_deriv ha hb hlt (hd b hb)
  rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hlt)] at hsl
  have hdm := hf_cvx.monotoneOn_deriv hd ha hb hab
  rw [kktAuxFunc_def, kktAuxFunc_def]; nlinarith [mem_Ioi.mp ha]

/-- Monotonicity of $h(x) = x f'(x) - f(x)$ on $[0, \infty)$ when $f$ is convex on $[0, \infty)$
and differentiable on $(0, \infty)$. -/
theorem monotoneOn_kktAuxFunc_Ici {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ici 0) f) (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0)) :
    MonotoneOn (kktAuxFunc f) (Set.Ici 0) := by
  intro a ha b _ hab
  rcases eq_or_lt_of_le hab with rfl | hlt; · exact le_rfl
  rcases eq_or_lt_of_le (mem_Ici.mp ha) with rfl | ha_pos
  · have hfb : DifferentiableAt ℝ f b := (hf_diff b hlt).differentiableAt (Ioi_mem_nhds hlt)
    have hsl := hf_cvx.slope_le_deriv (mem_Ici.mpr le_rfl) (mem_Ici.mpr hlt.le) hlt hfb
    rw [slope_def_field, sub_zero, div_le_iff₀ hlt] at hsl
    rw [kktAuxFunc_def, kktAuxFunc_def]; linarith
  · exact monotoneOn_kktAuxFunc_Ioi
      (hf_cvx.subset Ioi_subset_Ici_self (convex_Ioi 0)) hf_diff ha_pos (ha_pos.trans hlt) hab

/-- Strict monotonicity of $h(x) = x f'(x) - f(x)$ on $(0, \infty)$ when $f$ is strictly convex
and differentiable on $(0, \infty)$. -/
theorem strictMonoOn_kktAuxFunc_Ioi {f : ℝ → ℝ}
    (hf_scvx : StrictConvexOn ℝ (Set.Ioi 0) f) (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0)) :
    StrictMonoOn (kktAuxFunc f) (Set.Ioi 0) := by
  intro a ha b hb hlt
  have hd : ∀ x ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ f x :=
    fun x hx ↦ (hf_diff x hx).differentiableAt (Ioi_mem_nhds hx)
  have hsl := hf_scvx.convexOn.slope_le_deriv ha hb hlt (hd b hb)
  rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hlt)] at hsl
  have hdm := hf_scvx.strictMonoOn_deriv hd ha hb hlt
  rw [kktAuxFunc_def, kktAuxFunc_def]; nlinarith [mem_Ioi.mp ha]

/-- Proportional block allocation $z_i = C_{\mathcal{W}} y_i$ on `W`, $C_{\mathcal{U}} y_i$ on `U`,
and $C_{\mathcal{N}} y_i$ on the neutral classes. -/
def proportionalAlloc {ι : Type*} (W U : Finset ι) (cW cU cN : ℝ) (y : ι → ℝ) (i : ι) : ℝ := by
  classical
  exact if i ∈ W then cW * y i else if i ∈ U then cU * y i else cN * y i

theorem proportionalAlloc_of_mem_desirable {ι : Type*} {W U : Finset ι}
    (cW cU cN : ℝ) (y : ι → ℝ) {i : ι} (hi : i ∈ W) :
    proportionalAlloc W U cW cU cN y i = cW * y i := by
  unfold proportionalAlloc
  classical
  split_ifs
  rfl

theorem proportionalAlloc_of_mem_undesirable {ι : Type*} {W U : Finset ι}
    (hWU : ∀ j, j ∈ W → j ∈ U → False) (cW cU cN : ℝ) (y : ι → ℝ) {i : ι} (hi : i ∈ U) :
    proportionalAlloc W U cW cU cN y i = cU * y i := by
  have : i ∉ W := fun hW ↦ hWU i hW hi
  unfold proportionalAlloc
  classical
  split_ifs
  rfl

theorem proportionalAlloc_of_mem_neutral {ι : Type*} [Fintype ι] {W U : Finset ι}
    (cW cU cN : ℝ) (y : ι → ℝ) {i : ι} (hi : i ∈ neutralClasses W U) :
    proportionalAlloc W U cW cU cN y i = cN * y i := by
  obtain ⟨hiW, hiU⟩ := mem_neutralClasses_iff.mp hi
  unfold proportionalAlloc
  classical
  split_ifs
  rfl

@[simp]
theorem classMass_desirable_proportionalAlloc {ι : Type*} (W U : Finset ι)
    (cW cU cN : ℝ) (y : ι → ℝ) :
    classMass W (proportionalAlloc W U cW cU cN y) = cW * classMass W y := by
  rw [classMass_def, classMass_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi ↦ proportionalAlloc_of_mem_desirable cW cU cN y hi

/-- Undesirable class mass of `proportionalAlloc` for disjoint `W` and `U`. -/
theorem classMass_undesirable_proportionalAlloc {ι : Type*} {W U : Finset ι}
    (hWU : ∀ j, j ∈ W → j ∈ U → False) (cW cU cN : ℝ) (y : ι → ℝ) :
    classMass U (proportionalAlloc W U cW cU cN y) = cU * classMass U y := by
  rw [classMass_def, classMass_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi ↦ proportionalAlloc_of_mem_undesirable hWU cW cU cN y hi

@[simp]
theorem neutralMass_proportionalAlloc {ι : Type*} [Fintype ι] (W U : Finset ι)
    (cW cU cN : ℝ) (y : ι → ℝ) :
    neutralMass W U (proportionalAlloc W U cW cU cN y) = cN * neutralMass W U y := by
  rw [neutralMass_def, neutralMass_def, classMass_def, classMass_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi ↦ proportionalAlloc_of_mem_neutral cW cU cN y hi

/-- Total coordinate sum of `proportionalAlloc` across `ι`. -/
theorem sum_proportionalAlloc {ι : Type*} [Fintype ι] {W U : Finset ι}
    (hWU : ∀ j, j ∈ W → j ∈ U → False) (cW cU cN : ℝ) (y : ι → ℝ) :
    (∑ i : ι, proportionalAlloc W U cW cU cN y i) =
      cW * classMass W y + cU * classMass U y + cN * neutralMass W U y := by
  rw [← classMass_add_undesirable_add_neutral hWU (proportionalAlloc W U cW cU cN y),
    classMass_desirable_proportionalAlloc, classMass_undesirable_proportionalAlloc hWU,
    neutralMass_proportionalAlloc]

/-- KKT equality-constraint multiplier $\lambda = h(C_{\mathcal{N}}^{-1})$. -/
def kktLambda (f : ℝ → ℝ) (cN : ℝ) : ℝ := kktAuxFunc f cN⁻¹

theorem kktLambda_def (f : ℝ → ℝ) (cN : ℝ) : kktLambda f cN = kktAuxFunc f cN⁻¹ := by rfl

/-- KKT desirable-constraint multiplier $\mu_1 = h(C_{\mathcal{N}}^{-1}) -
h(C_{\mathcal{W}}^{-1})$. -/
def kktMu1 (f : ℝ → ℝ) (cW cN : ℝ) : ℝ := kktAuxFunc f cN⁻¹ - kktAuxFunc f cW⁻¹

theorem kktMu1_def (f : ℝ → ℝ) (cW cN : ℝ) :
    kktMu1 f cW cN = kktAuxFunc f cN⁻¹ - kktAuxFunc f cW⁻¹ := by rfl

/-- KKT undesirable-constraint multiplier $\mu_2 = h(C_{\mathcal{U}}^{-1}) -
h(C_{\mathcal{N}}^{-1})$. -/
def kktMu2 (f : ℝ → ℝ) (cU cN : ℝ) : ℝ := kktAuxFunc f cU⁻¹ - kktAuxFunc f cN⁻¹

theorem kktMu2_def (f : ℝ → ℝ) (cU cN : ℝ) :
    kktMu2 f cU cN = kktAuxFunc f cU⁻¹ - kktAuxFunc f cN⁻¹ := by rfl

private lemma hasDerivAt_persp_term {f : ℝ → ℝ} {y₀ z₀ : ℝ} (hz : z₀ ≠ 0)
    (hf : DifferentiableAt ℝ f (y₀ / z₀)) :
    HasDerivAt (fun t : ℝ ↦ t * f (y₀ / t)) (f (y₀ / z₀) - (y₀ / z₀) * deriv f (y₀ / z₀)) z₀ := by
  have hdiv : HasDerivAt (fun t : ℝ ↦ y₀ / t) (-y₀ / z₀ ^ 2) z₀ := by
    simpa [div_eq_mul_inv, neg_div, pow_two] using (hasDerivAt_inv hz).const_mul y₀
  convert (hasDerivAt_id' z₀).fun_mul (hf.hasDerivAt.comp z₀ hdiv) using 1
  · rfl
  · dsimp [Function.comp]; field_simp [hz]; ring

private lemma hasDerivAt_sum_update {ι : Type*} [DecidableEq ι] (S : Finset ι) (z : ι → ℝ)
    (i : ι) :
    HasDerivAt (fun t : ℝ ↦ ∑ j ∈ S, Function.update z i t j) (if i ∈ S then 1 else 0) (z i) := by
  simpa [Finset.sum_ite_eq'] using HasDerivAt.fun_sum (u := S)
    (A := fun j t ↦ Function.update z i t j) (A' := fun j ↦ if j = i then 1 else 0) (x := z i)
    fun j _ ↦ by
      by_cases hji : j = i
      · subst hji; simpa [Function.update_self] using hasDerivAt_id' (z j)
      · simpa [Function.update_of_ne hji, hji] using hasDerivAt_const (z i) (z j)

/-- Coordinate partial derivative of `kktLagrangian` with respect to `z i`. -/
theorem hasDerivAt_kktLagrangian_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ℝ → ℝ} {W U : Finset ι} (p q : ℝ) (y : ι → ℝ) (lam μ₁ μ₂ : ℝ)
    {z : ι → ℝ} {i : ι} (hz : z i ≠ 0) (hf : DifferentiableAt ℝ f (y i / z i)) :
    HasDerivAt (fun t : ℝ ↦ kktLagrangian f W U p q y lam μ₁ μ₂ (Function.update z i t))
      (f (y i / z i) - (y i / z i) * deriv f (y i / z i) + lam -
        (if i ∈ W then μ₁ else 0) + (if i ∈ U then μ₂ else 0)) (z i) := by
  have hsum_f : HasDerivAt
      (fun t : ℝ ↦ ∑ j : ι, Function.update z i t j * f (y j / Function.update z i t j))
      (f (y i / z i) - (y i / z i) * deriv f (y i / z i)) (z i) := by
    simpa using HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun j t ↦ Function.update z i t j * f (y j / Function.update z i t j))
      (A' := fun j ↦ if j = i then f (y i / z i) - (y i / z i) * deriv f (y i / z i) else 0)
      (x := z i) fun j _ ↦ by
        by_cases hji : j = i
        · subst hji; simpa [Function.update_self] using hasDerivAt_persp_term hz hf
        · simpa [Function.update_of_ne hji, hji] using hasDerivAt_const (z i) (z j * f (y j / z j))
  have hsum_all := hasDerivAt_sum_update Finset.univ z i
  simp only [Finset.mem_univ, ↓reduceIte] at hsum_all
  have htot := ((hsum_f.fun_add (hsum_all.const_mul lam)).fun_add
    (((hasDerivAt_const (z i) p).fun_sub (hasDerivAt_sum_update W z i)).const_mul μ₁)).fun_add
    (((hasDerivAt_sum_update U z i).fun_sub (hasDerivAt_const (z i) q)).const_mul μ₂)
  simp only [kktLagrangian_def, classMass_def]; convert htot using 1; split_ifs <;> ring

/-- Desirable-class KKT stationarity identity on `W` for `proportionalAlloc`. -/
theorem kkt_wanted_grad {ι : Type*} {W U : Finset ι} (f : ℝ → ℝ)
    {cW cU cN : ℝ} (hcW : cW ≠ 0) {y : ι → ℝ} {i : ι} (hi : i ∈ W) (hyi : y i ≠ 0) :
    let z := proportionalAlloc W U cW cU cN y
    f (y i / z i) - (y i / z i) * deriv f (y i / z i) + kktLambda f cN - kktMu1 f cW cN = 0 := by
  dsimp only; rw [proportionalAlloc_of_mem_desirable cW cU cN y hi,
    show y i / (cW * y i) = cW⁻¹ by field_simp [hcW, hyi],
    kktLambda_def, kktMu1_def, kktAuxFunc_def, kktAuxFunc_def]; ring

/-- Undesirable-class KKT stationarity identity on `U` for `proportionalAlloc`. -/
theorem kkt_unwanted_grad {ι : Type*} {W U : Finset ι} (hWU : ∀ j, j ∈ W → j ∈ U → False)
    (f : ℝ → ℝ) {cW cU cN : ℝ} (hcU : cU ≠ 0) {y : ι → ℝ} {i : ι} (hi : i ∈ U) (hyi : y i ≠ 0) :
    let z := proportionalAlloc W U cW cU cN y
    f (y i / z i) - (y i / z i) * deriv f (y i / z i) + kktLambda f cN + kktMu2 f cU cN = 0 := by
  dsimp only; rw [proportionalAlloc_of_mem_undesirable hWU cW cU cN y hi,
    show y i / (cU * y i) = cU⁻¹ by field_simp [hcU, hyi],
    kktLambda_def, kktMu2_def, kktAuxFunc_def, kktAuxFunc_def]; ring

/-- Neutral-class KKT stationarity identity on `neutralClasses W U` for `proportionalAlloc`. -/
theorem kkt_neutral_grad {ι : Type*} [Fintype ι] {W U : Finset ι} (f : ℝ → ℝ)
    {cW cU cN : ℝ} (hcN : cN ≠ 0) {y : ι → ℝ} {i : ι}
    (hi : i ∈ neutralClasses W U) (hyi : y i ≠ 0) :
    let z := proportionalAlloc W U cW cU cN y
    f (y i / z i) - (y i / z i) * deriv f (y i / z i) + kktLambda f cN = 0 := by
  dsimp only; rw [proportionalAlloc_of_mem_neutral cW cU cN y hi,
    show y i / (cN * y i) = cN⁻¹ by field_simp [hcN, hyi], kktLambda_def, kktAuxFunc_def]; ring

/-- Vanishing of the coordinate partial derivative of `kktLagrangian` at `proportionalAlloc` for
every supported coordinate `0 < y i`. -/
theorem deriv_kktLagrangian_proportionalAlloc_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ℝ → ℝ} (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0)) {W U : Finset ι}
    (hWU : ∀ j, j ∈ W → j ∈ U → False) (p q : ℝ) {cW cU cN : ℝ}
    (hcW : 0 < cW) (hcU : 0 < cU) (hcN : 0 < cN) {y : ι → ℝ} {i : ι} (hyi : 0 < y i) :
    let z := proportionalAlloc W U cW cU cN y
    deriv (fun t : ℝ ↦ kktLagrangian f W U p q y (kktLambda f cN)
      (kktMu1 f cW cN) (kktMu2 f cU cN) (Function.update z i t)) (z i) = 0 := by
  dsimp only; set z := proportionalAlloc W U cW cU cN y
  have hz_pos : 0 < z i := by
    dsimp [z]
    unfold proportionalAlloc
    classical
    split_ifs <;> positivity
  have hrat_pos : 0 < y i / z i := div_pos hyi hz_pos
  rw [(hasDerivAt_kktLagrangian_coord p q y (kktLambda f cN) (kktMu1 f cW cN) (kktMu2 f cU cN)
    hz_pos.ne' ((hf_diff _ hrat_pos).differentiableAt (Ioi_mem_nhds hrat_pos))).deriv]
  by_cases hiW : i ∈ W
  · have : i ∉ U := fun h ↦ hWU i hiW h
    split_ifs; simpa [z, add_zero] using kkt_wanted_grad (U := U) f hcW.ne' hiW hyi.ne'
  · by_cases hiU : i ∈ U
    · split_ifs; simpa [z, sub_zero] using kkt_unwanted_grad hWU f hcU.ne' hiU hyi.ne'
    · split_ifs
      simpa [z] using kkt_neutral_grad f hcN.ne' (mem_neutralClasses_iff.mpr ⟨hiW, hiU⟩) hyi.ne'

/-- Dual feasibility `0 ≤ μ₁ ∧ 0 ≤ μ₂` follows from `0 < cU ≤ cN ≤ cW` whenever `f` is convex
and differentiable on `(0, ∞)`. -/
theorem kkt_dual_feasibility_of_le {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ioi 0) f) (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    {cW cU cN : ℝ} (hcU : 0 < cU) (hUN : cU ≤ cN) (hNW : cN ≤ cW) :
    0 ≤ kktMu1 f cW cN ∧ 0 ≤ kktMu2 f cU cN := by
  have hcN : 0 < cN := hcU.trans_le hUN
  have hmono := monotoneOn_kktAuxFunc_Ioi hf_cvx hf_diff
  rw [kktMu1_def, kktMu2_def]
  exact ⟨sub_nonneg.mpr (hmono (inv_pos.mpr (hcN.trans_le hNW)) (inv_pos.mpr hcN)
    (inv_anti₀ hcN hNW)), sub_nonneg.mpr (hmono (inv_pos.mpr hcN) (inv_pos.mpr hcU)
    (inv_anti₀ hcU hUN))⟩

/-- Exact equivalence between dual feasibility `0 ≤ μ₁ ∧ 0 ≤ μ₂` and `cU ≤ cN ∧ cN ≤ cW` for
strictly convex differentiable generators on `(0, ∞)`. -/
theorem kkt_dual_feasibility_iff {f : ℝ → ℝ}
    (hf_scvx : StrictConvexOn ℝ (Set.Ioi 0) f) (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    {cW cU cN : ℝ} (hcW : 0 < cW) (hcU : 0 < cU) (hcN : 0 < cN) :
    0 ≤ kktMu1 f cW cN ∧ 0 ≤ kktMu2 f cU cN ↔ cU ≤ cN ∧ cN ≤ cW := by
  have hsmono := strictMonoOn_kktAuxFunc_Ioi hf_scvx hf_diff
  rw [kktMu1_def, kktMu2_def, sub_nonneg, sub_nonneg,
    hsmono.le_iff_le (inv_pos.mpr hcW) (inv_pos.mpr hcN),
    hsmono.le_iff_le (inv_pos.mpr hcN) (inv_pos.mpr hcU),
    inv_le_inv₀ hcW hcN, inv_le_inv₀ hcN hcU, and_comm]

private lemma mul_f_div_mul_eq (f : ℝ → ℝ) {c t : ℝ} (hc : c ≠ 0) :
    (c * t) * f (t / (c * t)) = c * t * f c⁻¹ := by
  by_cases ht : t = 0; · simp [ht]
  rw [show t / (c * t) = c⁻¹ by field_simp [hc, ht]]

private lemma isProbDist_proportionalAlloc {ι : Type*} [Fintype ι] {W U : Finset ι}
    (hWU : ∀ j, j ∈ W → j ∈ U → False) {cW cU cN : ℝ}
    (hcW : 0 ≤ cW) (hcU : 0 ≤ cU) (hcN : 0 ≤ cN) (y : StdSimplex ℝ ι)
    (hsum : cW * classMass W y.weights + cU * classMass U y.weights +
      cN * neutralMass W U y.weights = 1) :
    IsProbDist (proportionalAlloc W U cW cU cN y.weights) := by
  rw [isProbDist_iff]
  refine ⟨fun i ↦ ?_, (sum_proportionalAlloc hWU cW cU cN y.weights).trans hsum⟩
  unfold proportionalAlloc
  classical
  split_ifs <;> exact mul_nonneg (by assumption) (y.weights_nonneg i)

private lemma sum_proportionalAlloc_f_div {ι : Type*} [Fintype ι] {W U : Finset ι}
    (hWU : ∀ j, j ∈ W → j ∈ U → False) (f : ℝ → ℝ)
    {cW cU cN : ℝ} (hcW : cW ≠ 0) (hcU : cU ≠ 0) (hcN : cN ≠ 0) (y : ι → ℝ) :
    let z := proportionalAlloc W U cW cU cN y
    (∑ i : ι, z i * f (y i / z i)) =
      cW * classMass W y * f cW⁻¹ + cU * classMass U y * f cU⁻¹ +
        cN * neutralMass W U y * f cN⁻¹ := by
  intro z
  rw [← classMass_add_undesirable_add_neutral hWU (fun i ↦ z i * f (y i / z i)),
    neutralMass_def, classMass_def, classMass_def, classMass_def,
    classMass_def, classMass_def, neutralMass_def, classMass_def]
  congr 2 <;> rw [Finset.mul_sum, Finset.sum_mul] <;> refine Finset.sum_congr rfl fun i hi ↦ ?_
  · dsimp [z]; rw [proportionalAlloc_of_mem_desirable cW cU cN y hi, mul_f_div_mul_eq f hcW]
  · dsimp [z]; rw [proportionalAlloc_of_mem_undesirable hWU cW cU cN y hi, mul_f_div_mul_eq f hcU]
  · dsimp [z]; rw [proportionalAlloc_of_mem_neutral cW cU cN y hi, mul_f_div_mul_eq f hcN]

/-- KKT Case 1 (Region $B$ with $\mathcal{S}_{\mathcal{W}}(y) > 0$): primal/dual feasibility,
complementary slackness, and closed-form objective evaluation. -/
theorem kkt_case1_regionB {ι : Type*} [Fintype ι] {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ioi 0) f) (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    {W U : Finset ι} (hWU : ∀ j, j ∈ W → j ∈ U → False) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) {y : StdSimplex ℝ ι}
    (hy : (y.weights : ι → ℝ) ∈ regionB W U p q) (hsw_pos : 0 < classMass W y.weights) :
    let cW := p / classMass W y.weights
    let cUN := (1 - p) / (1 - classMass W y.weights)
    let z := proportionalAlloc W U cW cUN cUN y.weights
    (0 < cUN ∧ cUN < cW) ∧ (∃ hz : IsProbDist z, probDistToSimplex hz ∈ targetSet W U p q) ∧
      (0 ≤ kktMu1 f cW cUN ∧ kktMu2 f cUN cUN = 0 ∧
        kktMu1 f cW cUN * (p - classMass W z) = 0 ∧
        kktMu2 f cUN cUN * (q - classMass U z) = 0) ∧
      (∑ i : ι, z i * f (y.weights i / z i)) = closedFormDist f W U p q y.weights := by
  dsimp only
  set sw := classMass W y.weights; set su := classMass U y.weights
  set sn := neutralMass W U y.weights
  have hB := mem_regionB_iff.mp hy
  have hp1 : 0 < 1 - p := by linarith
  have h1sw : 0 < 1 - sw := by linarith [hB.1]
  have hsun : su + sn = 1 - sw := by linarith [simplex_mass_partition hWU y]
  set cW := p / sw; set cUN := (1 - p) / (1 - sw)
  set z := proportionalAlloc W U cW cUN cUN y.weights
  have hcW : 0 < cW := div_pos hp0 hsw_pos
  have hcUN : 0 < cUN := div_pos hp1 h1sw
  have hlt : cUN < cW :=
    ((div_lt_one h1sw).mpr (by linarith [hB.1])).trans ((one_lt_div hsw_pos).mpr hB.1)
  have hzW : classMass W z = p := by
    dsimp [z, cW]; rw [classMass_desirable_proportionalAlloc, div_mul_cancel₀ p hsw_pos.ne']
  have hzU : classMass U z ≤ q := by
    dsimp [z, cUN]; rw [classMass_undesirable_proportionalAlloc hWU]
    calc cUN * su ≤ cUN * ((1 - sw) * (q / (1 - p))) := mul_le_mul_of_nonneg_left hB.2 hcUN.le
      _ = q := by dsimp [cUN]; field_simp [hp1.ne', h1sw.ne']
  have h1 : cW * sw = p := div_mul_cancel₀ p hsw_pos.ne'
  have h2 : cUN * su + cUN * sn = 1 - p := by
    rw [← mul_add, hsun]; dsimp [cUN]; exact div_mul_cancel₀ (1 - p) h1sw.ne'
  have hz_prob := isProbDist_proportionalAlloc hWU hcW.le hcUN.le hcUN.le y (by linarith)
  have hdual := kkt_dual_feasibility_of_le hf_cvx hf_diff hcUN le_rfl hlt.le
  have hmu2 : kktMu2 f cUN cUN = 0 := by simp [kktMu2_def]
  refine ⟨⟨hcUN, hlt⟩, ⟨hz_prob, ?_⟩,
    ⟨hdual.1, hmu2, by rw [hzW, sub_self, mul_zero], by rw [hmu2, zero_mul]⟩, ?_⟩
  · rw [mem_targetSet_iff, coe_weights_probDistToSimplex]; exact ⟨hzW.ge, hzU⟩
  · rw [sum_proportionalAlloc_f_div hWU f hcW.ne' hcUN.ne' hcUN.ne',
      closedFormDist_of_mem_regionB f hy, show cW⁻¹ = sw / p from inv_div p sw,
      show cUN⁻¹ = (1 - sw) / (1 - p) from inv_div (1 - p) (1 - sw)]
    linear_combination f (sw / p) * h1 + f ((1 - sw) / (1 - p)) * h2

/-- KKT Case 2 (Region $C$ with $\mathcal{S}_{\mathcal{U}}(y) < 1$): primal/dual feasibility,
complementary slackness, and closed-form objective evaluation. -/
theorem kkt_case2_regionC {ι : Type*} [Fintype ι] {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ioi 0) f) (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    {W U : Finset ι} (hWU : ∀ j, j ∈ W → j ∈ U → False) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) {y : StdSimplex ℝ ι}
    (hy : (y.weights : ι → ℝ) ∈ regionC W U p q) (hsu_lt1 : classMass U y.weights < 1) :
    let cU := q / classMass U y.weights
    let cWN := (1 - q) / (1 - classMass U y.weights)
    let z := proportionalAlloc W U cWN cU cWN y.weights
    (0 < cU ∧ cU < cWN) ∧ (∃ hz : IsProbDist z, probDistToSimplex hz ∈ targetSet W U p q) ∧
      (kktMu1 f cWN cWN = 0 ∧ 0 ≤ kktMu2 f cU cWN ∧
        kktMu1 f cWN cWN * (p - classMass W z) = 0 ∧
        kktMu2 f cU cWN * (q - classMass U z) = 0) ∧
      (∑ i : ι, z i * f (y.weights i / z i)) = closedFormDist f W U p q y.weights := by
  dsimp only
  set sw := classMass W y.weights; set su := classMass U y.weights
  set sn := neutralMass W U y.weights
  have hC := mem_regionC_iff.mp hy
  have hsu_pos : 0 < su := hq0.trans hC.1
  have hq1 : 0 < 1 - q := by linarith
  have h1su : 0 < 1 - su := sub_pos.mpr hsu_lt1
  have hswn : sw + sn = 1 - su := by linarith [simplex_mass_partition hWU y]
  set cU := q / su; set cWN := (1 - q) / (1 - su)
  set z := proportionalAlloc W U cWN cU cWN y.weights
  have hcU : 0 < cU := div_pos hq0 hsu_pos
  have hlt : cU < cWN :=
    ((div_lt_one hsu_pos).mpr hC.1).trans ((one_lt_div h1su).mpr (by linarith [hC.1]))
  have hcWN : 0 < cWN := hcU.trans hlt
  have hzU : classMass U z = q := by
    dsimp [z, cU]; rw [classMass_undesirable_proportionalAlloc hWU, div_mul_cancel₀ q hsu_pos.ne']
  have hzW : p ≤ classMass W z := by
    dsimp [z, cWN]; rw [classMass_desirable_proportionalAlloc]
    calc p = cWN * ((1 - su) * (p / (1 - q))) := by dsimp [cWN]; field_simp [hq1.ne', h1su.ne']
      _ ≤ cWN * sw := mul_le_mul_of_nonneg_left hC.2 hcWN.le
  have h1 : cU * su = q := div_mul_cancel₀ q hsu_pos.ne'
  have h2 : cWN * sw + cWN * sn = 1 - q := by
    rw [← mul_add, hswn]; dsimp [cWN]; exact div_mul_cancel₀ (1 - q) h1su.ne'
  have hz_prob := isProbDist_proportionalAlloc hWU hcWN.le hcU.le hcWN.le y (by linarith)
  have hdual := kkt_dual_feasibility_of_le hf_cvx hf_diff hcU hlt.le le_rfl
  have hmu1 : kktMu1 f cWN cWN = 0 := by simp [kktMu1_def]
  refine ⟨⟨hcU, hlt⟩, ⟨hz_prob, ?_⟩,
    ⟨hmu1, hdual.2, by rw [hmu1, zero_mul], by rw [hzU, sub_self, mul_zero]⟩, ?_⟩
  · rw [mem_targetSet_iff, coe_weights_probDistToSimplex]; exact ⟨hzW, hzU.le⟩
  · rw [sum_proportionalAlloc_f_div hWU f hcWN.ne' hcU.ne' hcWN.ne',
      closedFormDist_of_mem_regionC f hp0 hq0 hpq hy, show cU⁻¹ = su / q from inv_div q su,
      show cWN⁻¹ = (1 - su) / (1 - q) from inv_div (1 - q) (1 - su)]
    linear_combination f (su / q) * h1 + f ((1 - su) / (1 - q)) * h2

/-- KKT Case 3 (Region $D$ with $\mathcal{S}_{\mathcal{W}}(y) > 0$): strict multiplier ordering
$0 < C_{\mathcal{U}} < C_{\mathcal{N}} < C_{\mathcal{W}}$, primal/dual feasibility, complementary
slackness, and closed-form objective evaluation. -/
theorem kkt_case3_regionD {ι : Type*} [Fintype ι] {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ioi 0) f) (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    {W U : Finset ι} (hWU : ∀ j, j ∈ W → j ∈ U → False) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) {y : StdSimplex ℝ ι}
    (hy : (y.weights : ι → ℝ) ∈ regionD W U p q) (hsw_pos : 0 < classMass W y.weights) :
    let cW := p / classMass W y.weights
    let cU := q / classMass U y.weights
    let cN := (1 - p - q) / neutralMass W U y.weights
    let z := proportionalAlloc W U cW cU cN y.weights
    (0 < cU ∧ cU < cN ∧ cN < cW) ∧
      (∃ hz : IsProbDist z, probDistToSimplex hz ∈ targetSet W U p q) ∧
      (0 ≤ kktMu1 f cW cN ∧ 0 ≤ kktMu2 f cU cN ∧
        kktMu1 f cW cN * (p - classMass W z) = 0 ∧
        kktMu2 f cU cN * (q - classMass U z) = 0) ∧
      (∑ i : ι, z i * f (y.weights i / z i)) = closedFormDist f W U p q y.weights := by
  dsimp only
  set sw := classMass W y.weights; set su := classMass U y.weights
  set sn := neutralMass W U y.weights
  have hpq1 : 0 < 1 - p - q := by linarith
  have hsu_pos : 0 < su := classMass_undesirable_pos_of_mem_regionD hq0 (by linarith) hy
  have hsn_pos : 0 < sn := neutralMass_pos_of_mem_regionD hWU hp0 (by linarith) hpq hy
  have hsn_eq : sn = 1 - sw - su := by linarith [simplex_mass_partition hWU y]
  set cW := p / sw; set cU := q / su; set cN := (1 - p - q) / sn
  set z := proportionalAlloc W U cW cU cN y.weights
  have hcW : 0 < cW := div_pos hp0 hsw_pos
  have hcU : 0 < cU := div_pos hq0 hsu_pos
  have hcN : 0 < cN := div_pos hpq1 hsn_pos
  have hratW := regionD_desirable_ratio_lt hp0 (by linarith) hpq hy
  have hratU := regionD_neutral_ratio_lt_undesirable (by linarith) hq0 hpq hy
  rw [← hsn_eq] at hratW hratU
  have hcU_lt_cN : cU < cN := by
    simpa [cU, cN, inv_div] using inv_strictAnti₀ (div_pos hsn_pos hpq1) hratU
  have hcN_lt_cW : cN < cW := by
    simpa [cN, cW, inv_div] using inv_strictAnti₀ (div_pos hsw_pos hp0) hratW
  have hzW : classMass W z = p := by
    dsimp [z, cW]; rw [classMass_desirable_proportionalAlloc, div_mul_cancel₀ p hsw_pos.ne']
  have hzU : classMass U z = q := by
    dsimp [z, cU]; rw [classMass_undesirable_proportionalAlloc hWU, div_mul_cancel₀ q hsu_pos.ne']
  have hz_prob := isProbDist_proportionalAlloc hWU hcW.le hcU.le hcN.le y (by
    dsimp [cW, cU, cN]; rw [div_mul_cancel₀ p hsw_pos.ne', div_mul_cancel₀ q hsu_pos.ne',
      div_mul_cancel₀ (1 - p - q) hsn_pos.ne']; ring)
  have hdual := kkt_dual_feasibility_of_le hf_cvx hf_diff hcU hcU_lt_cN.le hcN_lt_cW.le
  refine ⟨⟨hcU, hcU_lt_cN, hcN_lt_cW⟩, ⟨hz_prob, ?_⟩,
    ⟨hdual.1, hdual.2, by rw [hzW, sub_self, mul_zero], by rw [hzU, sub_self, mul_zero]⟩, ?_⟩
  · rw [mem_targetSet_iff, coe_weights_probDistToSimplex]; exact ⟨hzW.ge, hzU.le⟩
  · rw [sum_proportionalAlloc_f_div hWU f hcW.ne' hcU.ne' hcN.ne',
      closedFormDist_of_mem_regionD f hp0 hq0 hpq hy]; dsimp [cW, cU, cN]
    rw [inv_div p sw, inv_div q su, inv_div (1 - p - q) sn, div_mul_cancel₀ p hsw_pos.ne',
      div_mul_cancel₀ q hsu_pos.ne', div_mul_cancel₀ (1 - p - q) hsn_pos.ne', hsn_eq]

end KKTAnalysis

/-! ### 3. Closed-Form Statistical Target Distance on `Convexity.StdSimplex ℝ ι` -/

section ClosedFormTheorem

private lemma binary_f_nonneg {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    {a s : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ a * f (s / a) + (1 - a) * f ((1 - s) / (1 - a)) := by
  have ha1' : 0 < 1 - a := sub_pos.mpr ha1
  have hcomb : a • (s / a) + (1 - a) • ((1 - s) / (1 - a)) = (1 : ℝ) := by
    simp only [smul_eq_mul]; rw [mul_div_cancel₀ s ha0.ne', mul_div_cancel₀ (1 - s) ha1'.ne']; ring
  have hineq := hf_cvx.2 (mem_Ici.mpr (div_nonneg hs0 ha0.le))
    (mem_Ici.mpr (div_nonneg (sub_nonneg.mpr hs1) ha1'.le)) ha0.le ha1'.le (by ring)
  rw [hcomb, hf1] at hineq; simpa [smul_eq_mul] using hineq

/-- Nonnegativity of `closedFormDist` across `Convexity.StdSimplex ℝ ι` when `W` and `U` are
disjoint and `f` is convex on `[0, ∞)` with `f 1 = 0`. -/
theorem closedFormDist_nonneg {ι : Type*} [Finite ι] {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0) {W U : Finset ι}
    (hWU : ∀ i, i ∈ W → i ∈ U → False) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (y : StdSimplex ℝ ι) :
    0 ≤ closedFormDist f W U p q y.weights := by
  cases nonempty_fintype ι
  have hy_mem : (y.weights : ι → ℝ) ∈
      regionA W U p q ∪ regionB W U p q ∪ regionC W U p q ∪ regionD W U p q := by
    rw [regionA_union_B_union_C_union_D W U (by linarith) hq0]; trivial
  have hsw0 := classMass_nonneg_of_simplex W y; have hsw1 := classMass_le_one_of_simplex W y
  have hsu0 := classMass_nonneg_of_simplex U y; have hsu1 := classMass_le_one_of_simplex U y
  rcases hy_mem with ((hA | hB) | hC) | hD
  · rw [closedFormDist_of_mem_regionA f hA]
  · rw [closedFormDist_of_mem_regionB f hB]
    exact binary_f_nonneg hf_cvx hf1 hp0 (by linarith) hsw0 hsw1
  · rw [closedFormDist_of_mem_regionC f hp0 hq0 hpq hC]
    exact binary_f_nonneg hf_cvx hf1 hq0 (by linarith) hsu0 hsu1
  · rw [closedFormDist_of_mem_regionD f hp0 hq0 hpq hD]
    set sw := classMass W y.weights; set su := classMass U y.weights
    have hsn0 : 0 ≤ 1 - sw - su := by
      linarith [simplex_mass_partition hWU y, classMass_nonneg_of_simplex (neutralClasses W U) y,
        neutralMass_def W U y.weights]
    have hpq_pos : 0 < p + q := by linarith
    have hcomb : (p / (p + q)) • (sw / p) + (q / (p + q)) • (su / q) = (sw + su) / (p + q) := by
      simp only [smul_eq_mul]; field_simp [hp0.ne', hq0.ne', hpq_pos.ne']
    have hineq := hf_cvx.2 (mem_Ici.mpr (div_nonneg hsw0 hp0.le))
      (mem_Ici.mpr (div_nonneg hsu0 hq0.le)) (div_nonneg hp0.le hpq_pos.le)
      (div_nonneg hq0.le hpq_pos.le) (by rw [← add_div, div_self hpq_pos.ne'])
    rw [hcomb] at hineq
    have h1_mul := mul_le_mul_of_nonneg_left (by simpa [smul_eq_mul] using hineq) hpq_pos.le
    rw [show (p + q) * ((p / (p + q)) * f (sw / p) + (q / (p + q)) * f (su / q)) =
      p * f (sw / p) + q * f (su / q) by field_simp [hpq_pos.ne']] at h1_mul
    have h2 := binary_f_nonneg hf_cvx hf1 hpq_pos hpq (add_nonneg hsw0 hsu0) (by linarith)
    rw [show 1 - (sw + su) = 1 - sw - su by ring, show 1 - (p + q) = 1 - p - q by ring] at h2
    linarith

private lemma exists_supporting_slope_Ici {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ici 0) f) {r : ℝ} (hr : 0 < r) :
    ∃ m : ℝ, ∀ x ≥ 0, f r + m * (x - r) ≤ f x := by
  let g : ℝ → ℝ := fun s ↦ (f r - f s) / (r - s)
  let S : Set ℝ := g '' Set.Ico 0 r
  have hne : S.Nonempty := ⟨g 0, 0, ⟨le_rfl, hr⟩, rfl⟩
  have hbdd : BddAbove S := ⟨f (r + 1) - f r, by
    rintro _ ⟨s, ⟨hs0, hsr⟩, rfl⟩
    simpa [g] using hf_cvx.slope_mono_adjacent (mem_Ici.mpr hs0)
      (mem_Ici.mpr (by linarith)) hsr (lt_add_one r)⟩
  refine ⟨sSup S, fun x hx ↦ ?_⟩
  rcases lt_trichotomy x r with hlt | rfl | hgt
  · have hmul := mul_le_mul_of_nonneg_right (le_csSup hbdd ⟨x, ⟨hx, hlt⟩, rfl⟩) (sub_pos.mpr hlt).le
    dsimp [g] at hmul; rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hmul; linarith
  · simp
  · have hle : sSup S ≤ (f x - f r) / (x - r) := csSup_le hne fun _ ⟨s, ⟨hs0, hsr⟩, hgs⟩ ↦
      hgs ▸ hf_cvx.slope_mono_adjacent (mem_Ici.mpr hs0) (mem_Ici.mpr hx) hsr hgt
    have hmul := mul_le_mul_of_nonneg_right hle (sub_pos.mpr hgt).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr hgt).ne'] at hmul; linarith

private lemma intercept_antitone {f : ℝ → ℝ} {r₁ r₂ m₁ m₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ < r₂)
    (hm₁ : ∀ x ≥ 0, f r₁ + m₁ * (x - r₁) ≤ f x) (hm₂ : ∀ x ≥ 0, f r₂ + m₂ * (x - r₂) ≤ f x) :
    f r₂ - r₂ * m₂ ≤ f r₁ - r₁ * m₁ := by
  have hm_le : m₁ ≤ m₂ := by nlinarith [hm₁ r₂ (hr₁.trans h12).le, hm₂ r₁ hr₁.le, sub_pos.mpr h12]
  nlinarith [hm₁ r₂ (hr₁.trans h12).le, hm₂ r₁ hr₁.le]

private lemma persp_sub_ge_of_eq {f : ℝ → ℝ} {r m y z z₀ : ℝ}
    (hr : 0 < r) (hm : ∀ x ≥ 0, f r + m * (x - r) ≤ f x)
    (hz : 0 < z) (hz₀ : 0 < z₀) (hy : y = r * z₀) :
    (z - z₀) * (f r - r * m) ≤ z * f (y / z) - z₀ * f (y / z₀) := by
  have hy0 : 0 ≤ y := by rw [hy]; exact mul_nonneg hr.le hz₀.le
  have hmul := mul_le_mul_of_nonneg_left (hm (y / z) (div_nonneg hy0 hz.le)) hz.le
  have hident : z * (f r + m * (y / z - r)) = z₀ * f r + (z - z₀) * (f r - r * m) := by
    rw [hy]; field_simp [hz.ne']; ring
  rw [hy, mul_div_cancel_right₀ r hz₀.ne', ← hy]; linarith

private lemma persp_sub_ge_of_ge {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ici 0) f)
    {r m y z z₀ : ℝ} (hr : 0 < r) (hm : ∀ x ≥ 0, f r + m * (x - r) ≤ f x)
    (hy0 : 0 ≤ y) (hz₀ : 0 < z₀) (hzz₀ : z₀ ≤ z) (hrat : y / z₀ ≤ r) :
    (z - z₀) * (f r - r * m) ≤ z * f (y / z) - z₀ * f (y / z₀) := by
  have hz : 0 < z := hz₀.trans_le hzz₀
  rcases eq_or_lt_of_le hy0 with rfl | hy_pos
  · simp only [zero_div]
    linarith [mul_le_mul_of_nonneg_left (show f r - r * m ≤ f 0 by linarith [hm 0 le_rfl])
      (sub_nonneg.mpr hzz₀)]
  · rcases eq_or_lt_of_le hrat with heq | hlt
    · exact persp_sub_ge_of_eq hr hm hz hz₀ ((div_eq_iff hz₀.ne').mp heq)
    · obtain ⟨m₁, hm₁⟩ := exists_supporting_slope_Ici hf_cvx (div_pos hy_pos hz₀)
      exact (mul_le_mul_of_nonneg_left (intercept_antitone (div_pos hy_pos hz₀) hlt hm₁ hm)
        (sub_nonneg.mpr hzz₀)).trans
        (persp_sub_ge_of_eq (div_pos hy_pos hz₀) hm₁ hz hz₀ (div_mul_cancel₀ y hz₀.ne').symm)

private lemma persp_sub_ge_of_le {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ici 0) f)
    {r m y z z₀ : ℝ} (hr : 0 < r) (hm : ∀ x ≥ 0, f r + m * (x - r) ≤ f x)
    (hz : 0 < z) (hzz₀ : z ≤ z₀) (hrat : r ≤ y / z₀) :
    (z - z₀) * (f r - r * m) ≤ z * f (y / z) - z₀ * f (y / z₀) := by
  have hz₀ : 0 < z₀ := hz.trans_le hzz₀
  rcases eq_or_lt_of_le hrat with heq | hlt
  · exact persp_sub_ge_of_eq hr hm hz hz₀ ((div_eq_iff hz₀.ne').mp heq.symm)
  · obtain ⟨m₂, hm₂⟩ := exists_supporting_slope_Ici hf_cvx (hr.trans hlt)
    exact (mul_le_mul_of_nonpos_left (intercept_antitone hr hlt hm hm₂)
      (sub_nonpos.mpr hzz₀)).trans
      (persp_sub_ge_of_eq (hr.trans hlt) hm₂ hz hz₀ (div_mul_cancel₀ y hz₀.ne').symm)

private lemma binary_f_mono_right {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ici 0) f)
    {s a b : ℝ} (hs0 : 0 ≤ s) (hsa : s < a) (ha0 : 0 < a) (hab : a ≤ b) (hb1 : b < 1) :
    a * f (s / a) + (1 - a) * f ((1 - s) / (1 - a)) ≤
      b * f (s / b) + (1 - b) * f ((1 - s) / (1 - b)) := by
  obtain ⟨m, hm⟩ := exists_supporting_slope_Ici hf_cvx zero_lt_one
  have h1 := persp_sub_ge_of_ge (y := s) (z := b) (z₀ := a) hf_cvx zero_lt_one hm hs0 ha0 hab
    ((div_le_one ha0).mpr hsa.le)
  have h2 := persp_sub_ge_of_le (y := 1 - s) (z := 1 - b) (z₀ := 1 - a) hf_cvx zero_lt_one hm
    (sub_pos.mpr hb1) (by linarith) ((one_le_div (by linarith)).mpr (by linarith))
  have h0 : (b - a) * (f 1 - 1 * m) + (1 - b - (1 - a)) * (f 1 - 1 * m) = 0 := by ring
  linarith

private lemma pmfFDiv_simplex_eq_ofReal_sum {ι : Type*} [Fintype ι] {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hf0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) {y z : StdSimplex ℝ ι}
    (hsupp : ∀ i, z.weights i = 0 → y.weights i = 0) :
    pmfFDiv f (simplexToPMF y) (simplexToPMF z) =
      ENNReal.ofReal (∑ i : ι, z.weights i * f (y.weights i / z.weights i)) := by
  have hsub : (simplexToPMF y).support ⊆ (simplexToPMF z).support := fun i hi ↦ by
    rw [mem_support_simplexToPMF_iff] at hi ⊢
    exact lt_of_le_of_ne (z.weights_nonneg i) fun hz0 ↦ hi.ne' (hsupp i hz0.symm)
  rw [pmfFDiv_eq_ofReal_sum (hf_cvx.subset Ioi_subset_Ici_self (convex_Ioi 0)) hf1 hf0 hsub]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hzi
  · rw [simplexToPMF_apply, ENNReal.ofReal_eq_zero] at hzi
    simp [le_antisymm hzi (z.weights_nonneg i)]
  · rw [toReal_simplexToPMF_apply, toReal_simplexToPMF_apply]

private lemma classMass_compl_eq_one_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (y : StdSimplex ℝ ι) :
    classMass Sᶜ y.weights = 1 - classMass S y.weights := by
  have h := Finset.sum_add_sum_compl S y.weights
  rw [y.total_of_fintype, ← classMass_def, ← classMass_def] at h; linarith

private lemma classMass_pos_of_pos_of_supp {ι : Type*} {S : Finset ι} {y z : StdSimplex ℝ ι}
    (hy : 0 < classMass S y.weights) (hsupp : ∀ i, z.weights i = 0 → y.weights i = 0) :
    0 < classMass S z.weights := by
  rw [classMass_def] at hy ⊢; by_contra hnp
  have hz0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ z.weights_nonneg i).mp
    (le_antisymm (not_lt.mp hnp) (Finset.sum_nonneg fun i _ ↦ z.weights_nonneg i))
  linarith [Finset.sum_eq_zero fun i hi ↦ hsupp i (hz0 i hi)]

private lemma sum_mul_f_div_le_classMass {ι : Type*} {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ici 0) f) (S : Finset ι) {y z : StdSimplex ℝ ι}
    (hsupp : ∀ i, z.weights i = 0 → y.weights i = 0) (hzS : 0 < classMass S z.weights) :
    classMass S z.weights * f (classMass S y.weights / classMass S z.weights) ≤
      ∑ i ∈ S, z.weights i * f (y.weights i / z.weights i) := by
  rw [classMass_def] at hzS ⊢; rw [classMass_def]
  exact sum_mul_f_div_le hf_cvx S (fun i _ ↦ z.weights_nonneg i)
    (fun i _ ↦ y.weights_nonneg i) (fun i _ ↦ hsupp i) hzS

private lemma two_block_sum_ge {ι : Type*} [Fintype ι] {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ici 0) f) (S : Finset ι) {a : ℝ} (ha0 : 0 < a)
    {y z : StdSimplex ℝ ι} (hsupp : ∀ i, z.weights i = 0 → y.weights i = 0)
    (hys : classMass S y.weights < a) (hzs : a ≤ classMass S z.weights) :
    a * f (classMass S y.weights / a) + (1 - a) * f ((1 - classMass S y.weights) / (1 - a)) ≤
      ∑ i : ι, z.weights i * f (y.weights i / z.weights i) := by
  classical
  have hys_c := classMass_compl_eq_one_sub S y; have hzs_c := classMass_compl_eq_one_sub S z
  have h1zs : 0 < classMass Sᶜ z.weights := classMass_pos_of_pos_of_supp
    (by rw [hys_c]; linarith [classMass_le_one_of_simplex S z]) hsupp
  have hj1 := sum_mul_f_div_le_classMass hf_cvx S hsupp (ha0.trans_le hzs)
  have hj2 := sum_mul_f_div_le_classMass hf_cvx Sᶜ hsupp h1zs
  have htot := Finset.sum_add_sum_compl S (fun i ↦ z.weights i * f (y.weights i / z.weights i))
  rw [hys_c, hzs_c] at hj2; rw [hzs_c] at h1zs
  linarith [binary_f_mono_right hf_cvx (classMass_nonneg_of_simplex S y) hys ha0 hzs (by linarith)]

/-- Lower-bound half of the closed-form theorem: for every `z ∈ targetSet W U p q`,
`ENNReal.ofReal (closedFormDist f W U p q y.weights) ≤ pmfFDiv f (simplexToPMF y) (simplexToPMF z)`.
-/
theorem ofReal_closedFormDist_le_pmfFDiv {ι : Type*} [Fintype ι] {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hf0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) {W U : Finset ι}
    (hWU : ∀ i, i ∈ W → i ∈ U → False) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (y : StdSimplex ℝ ι) {z : StdSimplex ℝ ι} (hz : z ∈ targetSet W U p q) :
    ENNReal.ofReal (closedFormDist f W U p q y.weights) ≤
      pmfFDiv f (simplexToPMF y) (simplexToPMF z) := by
  classical
  by_cases hsub : (simplexToPMF y).support ⊆ (simplexToPMF z).support; swap
  · rw [pmfFDiv_of_not_support_subset f hsub]; exact le_top
  have hsupp : ∀ i, z.weights i = 0 → y.weights i = 0 := fun i hzi ↦ by
    by_contra hyi
    have hy_pos : 0 < y.weights i := lt_of_le_of_ne (y.weights_nonneg i) (Ne.symm hyi)
    linarith [(mem_support_simplexToPMF_iff z i).mp
      (hsub ((mem_support_simplexToPMF_iff y i).mpr hy_pos))]
  rw [pmfFDiv_simplex_eq_ofReal_sum hf_cvx hf1 hf0 hsupp]
  apply ENNReal.ofReal_le_ofReal
  obtain ⟨hzw_ge, hzu_le⟩ := mem_targetSet_iff.mp hz
  have hy_mem : (y.weights : ι → ℝ) ∈
      regionA W U p q ∪ regionB W U p q ∪ regionC W U p q ∪ regionD W U p q := by
    rw [regionA_union_B_union_C_union_D W U (by linarith) hq0]; trivial
  rcases hy_mem with ((hA | hB) | hC) | hD
  · rw [closedFormDist_of_mem_regionA f hA]
    refine (pmfFDiv_real_sum_nonneg (hf_cvx.subset Ioi_subset_Ici_self (convex_Ioi 0))
      hf1 hf0 hsub).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    split_ifs with hzi
    · rw [simplexToPMF_apply, ENNReal.ofReal_eq_zero] at hzi
      simp [le_antisymm hzi (z.weights_nonneg i)]
    · rw [toReal_simplexToPMF_apply, toReal_simplexToPMF_apply]
  · rw [closedFormDist_of_mem_regionB f hB]
    exact two_block_sum_ge hf_cvx W hp0 hsupp (mem_regionB_iff.mp hB).1 hzw_ge
  · rw [closedFormDist_of_mem_regionC f hp0 hq0 hpq hC]
    have h := two_block_sum_ge hf_cvx Uᶜ (a := 1 - q) (by linarith) hsupp
      (by rw [classMass_compl_eq_one_sub]; linarith [(mem_regionC_iff.mp hC).1])
      (by rw [classMass_compl_eq_one_sub]; linarith)
    rwa [classMass_compl_eq_one_sub, sub_sub_cancel, sub_sub_cancel, add_comm] at h
  · rw [closedFormDist_of_mem_regionD f hp0 hq0 hpq hD]
    set sw := classMass W y.weights; set su := classMass U y.weights
    set zw := classMass W z.weights; set zu := classMass U z.weights
    set N := neutralClasses W U
    set sn := classMass N y.weights; set zn := classMass N z.weights
    have hy_part := simplex_mass_partition hWU y; have hz_part := simplex_mass_partition hWU z
    rw [neutralMass_def] at hy_part hz_part
    have hsn_eq : 1 - sw - su = sn := by linarith
    have hpq1 : 0 < 1 - p - q := by linarith
    have hsu_pos : 0 < su := classMass_undesirable_pos_of_mem_regionD hq0 (by linarith) hD
    have hsn_pos : 0 < sn := by
      have := neutralMass_pos_of_mem_regionD hWU hp0 (by linarith) hpq hD
      rwa [neutralMass_def] at this
    have hzu_pos : 0 < zu := classMass_pos_of_pos_of_supp hsu_pos hsupp
    have hzn_pos : 0 < zn := classMass_pos_of_pos_of_supp hsn_pos hsupp
    have hjW := sum_mul_f_div_le_classMass hf_cvx W hsupp (hp0.trans_le hzw_ge)
    have hjU := sum_mul_f_div_le_classMass hf_cvx U hsupp hzu_pos
    have hjN := sum_mul_f_div_le_classMass hf_cvx N hsupp hzn_pos
    have htot := classMass_add_undesirable_add_neutral hWU
      (fun i ↦ z.weights i * f (y.weights i / z.weights i))
    rw [neutralMass_def, classMass_def, classMass_def, classMass_def] at htot
    set rN := sn / (1 - p - q)
    have hrN : 0 < rN := div_pos hsn_pos hpq1
    obtain ⟨m, hm⟩ := exists_supporting_slope_Ici hf_cvx hrN
    have hratW := (regionD_desirable_ratio_lt hp0 (by linarith) hpq hD).le
    have hratU := (regionD_neutral_ratio_lt_undesirable (by linarith) hq0 hpq hD).le
    rw [hsn_eq] at hratW hratU ⊢
    have h1 := persp_sub_ge_of_ge hf_cvx hrN hm (classMass_nonneg_of_simplex W y) hp0 hzw_ge hratW
    have h2 := persp_sub_ge_of_le hf_cvx hrN hm hzu_pos hzu_le hratU
    have h3 := persp_sub_ge_of_eq hrN hm hzn_pos hpq1 (div_mul_cancel₀ sn hpq1.ne').symm
    have hcomb : (zw - p) * (f rN - rN * m) + (zu - q) * (f rN - rN * m) +
        (zn - (1 - p - q)) * (f rN - rN * m) = 0 := by
      rw [← add_mul, ← add_mul, show zw - p + (zu - q) + (zn - (1 - p - q)) = 0 by linarith,
        zero_mul]
    linarith

private def allocBlock {ι : Type*} (S T : Finset ι) (m : ℝ) (y : StdSimplex ℝ ι) (i : ι) : ℝ := by
  classical
  exact if 0 < classMass S y.weights then (m / classMass S y.weights) * y.weights i
    else if i ∈ T then m / (T.card : ℝ) else 0

private lemma allocBlock_of_pos {ι : Type*} {S : Finset ι} (T : Finset ι) (m : ℝ)
    {y : StdSimplex ℝ ι} (hs : 0 < classMass S y.weights) (i : ι) :
    allocBlock S T m y i = (m / classMass S y.weights) * y.weights i := by
  unfold allocBlock
  classical
  split_ifs
  rfl

private lemma allocBlock_of_not_pos {ι : Type*} [DecidableEq ι] {S : Finset ι} (T : Finset ι)
    (m : ℝ) {y : StdSimplex ℝ ι} (hs : ¬ 0 < classMass S y.weights) (i : ι) :
    allocBlock S T m y i = if i ∈ T then m / (T.card : ℝ) else 0 := by
  unfold allocBlock
  classical
  split_ifs <;> rfl

private lemma allocBlock_props {ι : Type*} (f : ℝ → ℝ) {S T : Finset ι}
    (hTS : T ⊆ S) (hT : T.Nonempty) {m : ℝ} (hm : 0 < m) (y : StdSimplex ℝ ι) :
    (∀ i ∈ S, 0 ≤ allocBlock S T m y i) ∧ (∑ i ∈ S, allocBlock S T m y i) = m ∧
      (∀ i ∈ S, allocBlock S T m y i = 0 → y.weights i = 0) ∧
      (∑ i ∈ S, allocBlock S T m y i * f (y.weights i / allocBlock S T m y i)) =
        m * f (classMass S y.weights / m) := by
  classical
  have hcard_pos : (0 : ℝ) < T.card := Nat.cast_pos.mpr hT.card_pos
  by_cases hs : 0 < classMass S y.weights
  · have hc_pos : 0 < m / classMass S y.weights := div_pos hm hs
    have hpt := allocBlock_of_pos T m hs
    refine ⟨fun i _ ↦ by rw [hpt]; exact mul_nonneg hc_pos.le (y.weights_nonneg i),
      by simp_rw [hpt, ← Finset.mul_sum, ← classMass_def, div_mul_cancel₀ m hs.ne'],
      fun i _ h0 ↦ ((mul_eq_zero.mp (by rwa [hpt] at h0)).resolve_left hc_pos.ne'), ?_⟩
    have hcongr : ∀ i ∈ S, allocBlock S T m y i * f (y.weights i / allocBlock S T m y i) =
        (m / classMass S y.weights) * y.weights i * f (classMass S y.weights / m) :=
      fun i _ ↦ by rw [hpt, mul_f_div_mul_eq f hc_pos.ne', inv_div]
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul, ← Finset.mul_sum, ← classMass_def,
      div_mul_cancel₀ m hs.ne']
  · have hs0 : classMass S y.weights = 0 :=
      le_antisymm (not_lt.mp hs) (classMass_nonneg_of_simplex S y)
    have hy0 : ∀ i ∈ S, y.weights i = 0 := (Finset.sum_eq_zero_iff_of_nonneg
      fun i _ ↦ y.weights_nonneg i).mp (by rwa [classMass_def] at hs0)
    have hpt := allocBlock_of_not_pos T m hs
    have hsum : (∑ i ∈ S, allocBlock S T m y i) = m := by
      simp_rw [hpt]; rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hTS, Finset.sum_const,
        nsmul_eq_mul, mul_div_cancel₀ m hcard_pos.ne']
    refine ⟨fun i _ ↦ by rw [hpt]; split_ifs <;> positivity, hsum, fun i hi _ ↦ hy0 i hi, ?_⟩
    rw [Finset.sum_congr rfl fun i hi ↦ show
        allocBlock S T m y i * f (y.weights i / allocBlock S T m y i) =
        allocBlock S T m y i * f (classMass S y.weights / m) by rw [hy0 i hi, hs0, zero_div,
          zero_div], ← Finset.sum_mul, hsum]

private lemma sum_f_congr_eq {ι : Type*} (f : ℝ → ℝ) {S : Finset ι} {y zv b : ι → ℝ}
    (h : ∀ i ∈ S, zv i = b i) :
    (∑ i ∈ S, zv i * f (y i / zv i)) = ∑ i ∈ S, b i * f (y i / b i) :=
  Finset.sum_congr rfl fun i hi ↦ by rw [h i hi]

private lemma nonempty_of_classMass_pos {ι : Type*} {S : Finset ι} {y : ι → ℝ}
    (h : 0 < classMass S y) : S.Nonempty := by
  rw [classMass_def] at h; by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at h; exact lt_irrefl 0 h

private lemma two_block_alloc_spec {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hf0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) {S T₁ T₂ : Finset ι}
    (hT₁ : T₁ ⊆ S) (hT₁_ne : T₁.Nonempty) (hT₂ : T₂ ⊆ Sᶜ) (hT₂_ne : T₂.Nonempty)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (y : StdSimplex ℝ ι) :
    let zv : ι → ℝ := fun i ↦ if i ∈ S then allocBlock S T₁ a y i else allocBlock Sᶜ T₂ (1 - a) y i
    ∃ hz : IsProbDist zv, classMass S zv = a ∧
      pmfFDiv f (simplexToPMF y) (simplexToPMF (probDistToSimplex hz)) =
        ENNReal.ofReal (a * f (classMass S y.weights / a) +
          (1 - a) * f ((1 - classMass S y.weights) / (1 - a))) := by
  intro zv
  obtain ⟨hnn1, hsum1, hsup1, hdiv1⟩ := allocBlock_props f hT₁ hT₁_ne ha0 y
  obtain ⟨hnn2, hsum2, hsup2, hdiv2⟩ := allocBlock_props f hT₂ hT₂_ne (sub_pos.mpr ha1) y
  have hzv1 : ∀ i ∈ S, zv i = allocBlock S T₁ a y i := fun i hi ↦ by dsimp [zv]; split_ifs; rfl
  have hzv2 : ∀ i ∈ Sᶜ, zv i = allocBlock Sᶜ T₂ (1 - a) y i := fun i hi ↦ by
    have : i ∉ S := Finset.mem_compl.mp hi; dsimp [zv]; split_ifs; rfl
  have hz : IsProbDist zv := isProbDist_iff.mpr ⟨fun i ↦ by
      by_cases hi : i ∈ S
      · rw [hzv1 i hi]; exact hnn1 i hi
      · rw [hzv2 i (Finset.mem_compl.mpr hi)]; exact hnn2 i (Finset.mem_compl.mpr hi),
    by rw [← Finset.sum_add_sum_compl S zv, Finset.sum_congr rfl hzv1, Finset.sum_congr rfl hzv2,
      hsum1, hsum2]; ring⟩
  have hsupp : ∀ i, (probDistToSimplex hz).weights i = 0 → y.weights i = 0 := fun i h0 ↦ by
    rw [weights_probDistToSimplex] at h0
    by_cases hi : i ∈ S
    · rw [hzv1 i hi] at h0; exact hsup1 i hi h0
    · rw [hzv2 i (Finset.mem_compl.mpr hi)] at h0; exact hsup2 i (Finset.mem_compl.mpr hi) h0
  refine ⟨hz, by rw [classMass_def, Finset.sum_congr rfl hzv1, hsum1], ?_⟩
  rw [pmfFDiv_simplex_eq_ofReal_sum hf_cvx hf1 hf0 hsupp]; congr 1
  simp_rw [weights_probDistToSimplex]
  rw [← Finset.sum_add_sum_compl S (fun i ↦ zv i * f (y.weights i / zv i)),
    sum_f_congr_eq f hzv1, sum_f_congr_eq f hzv2, hdiv1, hdiv2, classMass_compl_eq_one_sub S y]

/-- Explicit minimizer attainment in `targetSet W U p q` across all four regions on
`Convexity.StdSimplex ℝ ι`. -/
theorem exists_minimizer_closedFormDist {ι : Type*} [Fintype ι] {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hf0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) {W U : Finset ι}
    (hWU : ∀ i, i ∈ W → i ∈ U → False) (hW : W.Nonempty) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (y : StdSimplex ℝ ι) :
    ∃ z ∈ targetSet W U p q,
      pmfFDiv f (simplexToPMF y) (simplexToPMF z) =
        ENNReal.ofReal (closedFormDist f W U p q y.weights) := by
  classical
  have hy_mem : (y.weights : ι → ℝ) ∈
      regionA W U p q ∪ regionB W U p q ∪ regionC W U p q ∪ regionD W U p q := by
    rw [regionA_union_B_union_C_union_D W U (by linarith) hq0]; trivial
  rcases hy_mem with ((hA | hB) | hC) | hD
  · exact ⟨y, weights_mem_regionA_iff_mem_targetSet.mp hA, by
      rw [pmfFDiv_self hf1, closedFormDist_of_mem_regionA f hA, ENNReal.ofReal_zero]⟩
  · have hB' := mem_regionB_iff.mp hB; have hsw_c := classMass_compl_eq_one_sub W y
    have h1sw_pos : 0 < classMass Wᶜ y.weights := by rw [hsw_c]; linarith [hB'.1]
    obtain ⟨hz, hzW, hdiv⟩ := two_block_alloc_spec hf_cvx hf1 hf0 Subset.rfl hW
      Subset.rfl (nonempty_of_classMass_pos h1sw_pos) hp0 (by linarith) y
    refine ⟨probDistToSimplex hz, ?_, hdiv.trans (by rw [closedFormDist_of_mem_regionB f hB])⟩
    rw [mem_targetSet_iff, coe_weights_probDistToSimplex]; refine ⟨hzW.ge, ?_⟩
    have hU_congr : ∀ i ∈ U,
        (if i ∈ W then allocBlock W W p y i else allocBlock Wᶜ Wᶜ (1 - p) y i) =
          ((1 - p) / (1 - classMass W y.weights)) * y.weights i := fun i hi ↦ by
      have : i ∉ W := fun h ↦ hWU i h hi; split_ifs
      rw [allocBlock_of_pos Wᶜ (1 - p) h1sw_pos, hsw_c]
    rw [classMass_def, Finset.sum_congr rfl hU_congr, ← Finset.mul_sum, ← classMass_def]
    have hp1 : 0 < 1 - p := by linarith
    have h1sw' : 0 < 1 - classMass W y.weights := by linarith [hB'.1]
    calc ((1 - p) / (1 - classMass W y.weights)) * classMass U y.weights
        ≤ ((1 - p) / (1 - classMass W y.weights)) *
            ((1 - classMass W y.weights) * (q / (1 - p))) :=
          mul_le_mul_of_nonneg_left hB'.2 (div_pos hp1 h1sw').le
      _ = q := by field_simp [hp1.ne', h1sw'.ne']
  · have hC' := mem_regionC_iff.mp hC; have hsu_c := classMass_compl_eq_one_sub U y
    have hW_sub_Uc : W ⊆ Uᶜ := fun i hi ↦ Finset.mem_compl.mpr fun hiU ↦ hWU i hi hiU
    obtain ⟨hz, hzU, hdiv⟩ := two_block_alloc_spec hf_cvx hf1 hf0 Subset.rfl
      (nonempty_of_classMass_pos (hq0.trans hC'.1)) hW_sub_Uc hW hq0 (by linarith) y
    refine ⟨probDistToSimplex hz, ?_,
      hdiv.trans (by rw [closedFormDist_of_mem_regionC f hp0 hq0 hpq hC])⟩
    rw [mem_targetSet_iff, coe_weights_probDistToSimplex, classMass_def]; refine ⟨?_, hzU.le⟩
    have hq1 : 0 < 1 - q := by linarith
    by_cases h1su : 0 < classMass Uᶜ y.weights
    · have hW_congr : ∀ i ∈ W,
          (if i ∈ U then allocBlock U U q y i else allocBlock Uᶜ W (1 - q) y i) =
            ((1 - q) / (1 - classMass U y.weights)) * y.weights i := fun i hi ↦ by
        have : i ∉ U := fun hiU ↦ hWU i hi hiU; split_ifs
        rw [allocBlock_of_pos W (1 - q) h1su, hsu_c]
      rw [Finset.sum_congr rfl hW_congr, ← Finset.mul_sum, ← classMass_def]
      have h1su' : 0 < 1 - classMass U y.weights := by rwa [← hsu_c]
      calc p = ((1 - q) / (1 - classMass U y.weights)) *
              ((1 - classMass U y.weights) * (p / (1 - q))) := by field_simp [hq1.ne', h1su'.ne']
        _ ≤ ((1 - q) / (1 - classMass U y.weights)) * classMass W y.weights :=
              mul_le_mul_of_nonneg_left hC'.2 (div_pos hq1 h1su').le
    · have hW_congr : ∀ i ∈ W,
          (if i ∈ U then allocBlock U U q y i else allocBlock Uᶜ W (1 - q) y i) =
            (1 - q) / (W.card : ℝ) := fun i hi ↦ by
        have : i ∉ U := fun hiU ↦ hWU i hi hiU; split_ifs
        rw [allocBlock_of_not_pos W (1 - q) h1su]; split_ifs; rfl
      have hcard_pos : (0 : ℝ) < W.card := Nat.cast_pos.mpr hW.card_pos
      rw [Finset.sum_congr rfl hW_congr, Finset.sum_const, nsmul_eq_mul,
        mul_div_cancel₀ (1 - q) hcard_pos.ne']; linarith
  · set N := neutralClasses W U
    have hpq1 : 0 < 1 - p - q := by linarith
    have hsu_pos := classMass_undesirable_pos_of_mem_regionD hq0 (by linarith) hD
    have hN_ne := neutralClasses_nonempty_of_mem_regionD hWU hp0 (by linarith) hpq hD
    let zv : ι → ℝ := fun i ↦ if i ∈ W then allocBlock W W p y i
      else if i ∈ U then allocBlock U U q y i else allocBlock N N (1 - p - q) y i
    obtain ⟨hnnW, hsumW, hsupW, hdivW⟩ := allocBlock_props f Subset.rfl hW hp0 y
    obtain ⟨hnnU, hsumU, hsupU, hdivU⟩ :=
      allocBlock_props f Subset.rfl (nonempty_of_classMass_pos hsu_pos) hq0 y
    obtain ⟨hnnN, hsumN, hsupN, hdivN⟩ := allocBlock_props f Subset.rfl hN_ne hpq1 y
    have hzv_W : ∀ i ∈ W, zv i = allocBlock W W p y i := fun i hi ↦ by dsimp [zv]; split_ifs; rfl
    have hzv_U : ∀ i ∈ U, zv i = allocBlock U U q y i := fun i hi ↦ by
      have : i ∉ W := fun hiW ↦ hWU i hiW hi; dsimp [zv]; split_ifs; rfl
    have hzv_N : ∀ i ∈ N, zv i = allocBlock N N (1 - p - q) y i := fun i hi ↦ by
      obtain ⟨hiW, hiU⟩ := mem_neutralClasses_iff.mp hi; dsimp [zv]; split_ifs; rfl
    have hzv_prob : IsProbDist zv := isProbDist_iff.mpr ⟨fun i ↦ by
        by_cases hiW : i ∈ W; · rw [hzv_W i hiW]; exact hnnW i hiW
        by_cases hiU : i ∈ U; · rw [hzv_U i hiU]; exact hnnU i hiU
        rw [hzv_N i (mem_neutralClasses_iff.mpr ⟨hiW, hiU⟩)]
        exact hnnN i (mem_neutralClasses_iff.mpr ⟨hiW, hiU⟩),
      by rw [← classMass_add_undesirable_add_neutral hWU zv, neutralMass_def, classMass_def,
        classMass_def, classMass_def, Finset.sum_congr rfl hzv_W, Finset.sum_congr rfl hzv_U,
        Finset.sum_congr rfl hzv_N, hsumW, hsumU, hsumN]; ring⟩
    refine ⟨probDistToSimplex hzv_prob, ?_, ?_⟩
    · rw [mem_targetSet_iff, coe_weights_probDistToSimplex, classMass_def, classMass_def,
        Finset.sum_congr rfl hzv_W, Finset.sum_congr rfl hzv_U, hsumW, hsumU]
      exact ⟨le_rfl, le_rfl⟩
    · have hsupp : ∀ i, (probDistToSimplex hzv_prob).weights i = 0 → y.weights i = 0 :=
          fun i h0 ↦ by
        rw [weights_probDistToSimplex] at h0
        by_cases hiW : i ∈ W; · rw [hzv_W i hiW] at h0; exact hsupW i hiW h0
        by_cases hiU : i ∈ U; · rw [hzv_U i hiU] at h0; exact hsupU i hiU h0
        rw [hzv_N i (mem_neutralClasses_iff.mpr ⟨hiW, hiU⟩)] at h0
        exact hsupN i (mem_neutralClasses_iff.mpr ⟨hiW, hiU⟩) h0
      rw [pmfFDiv_simplex_eq_ofReal_sum hf_cvx hf1 hf0 hsupp,
        closedFormDist_of_mem_regionD f hp0 hq0 hpq hD]; congr 1
      simp_rw [weights_probDistToSimplex]
      rw [← classMass_add_undesirable_add_neutral hWU (fun i ↦ zv i * f (y.weights i / zv i)),
        neutralMass_def, classMass_def, classMass_def, classMass_def,
        sum_f_congr_eq f hzv_W, sum_f_congr_eq f hzv_U, sum_f_congr_eq f hzv_N, hdivW, hdivU, hdivN]
      have hy_part := simplex_mass_partition hWU y; rw [neutralMass_def] at hy_part
      rw [show classMass N y.weights = 1 - classMass W y.weights - classMass U y.weights by
        dsimp [N]; linarith]

/-- Exact closed-form evaluation of the extended-real statistical target distance
`targetDistance f y (targetSet W U p q)` on `Convexity.StdSimplex ℝ ι`. -/
theorem targetDistance_eq_ofReal_closedFormDist {ι : Type*} [Fintype ι] {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hf0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) {W U : Finset ι}
    (hWU : ∀ i, i ∈ W → i ∈ U → False) (hW : W.Nonempty) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (y : StdSimplex ℝ ι) :
    targetDistance f y (targetSet W U p q) =
      ENNReal.ofReal (closedFormDist f W U p q y.weights) :=
  le_antisymm
    (let ⟨_, hz, hval⟩ := exists_minimizer_closedFormDist hf_cvx hf1 hf0 hWU hW hp0 hq0 hpq y
     (targetDistance_le_of_mem f y hz).trans_eq hval)
    (le_targetDistance_iff.mpr fun _ hz ↦
      ofReal_closedFormDist_le_pmfFDiv hf_cvx hf1 hf0 hWU hp0 hq0 hpq y hz)

/-- Exact closed-form evaluation of the real-valued statistical target distance
`realTargetDistance f y (targetSet W U p q)` on `Convexity.StdSimplex ℝ ι`. -/
theorem realTargetDistance_eq_closedFormDist {ι : Type*} [Fintype ι] {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hf0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) {W U : Finset ι}
    (hWU : ∀ i, i ∈ W → i ∈ U → False) (hW : W.Nonempty) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (y : StdSimplex ℝ ι) :
    realTargetDistance f y (targetSet W U p q) = closedFormDist f W U p q y.weights := by
  rw [realTargetDistance_def,
    targetDistance_eq_ofReal_closedFormDist hf_cvx hf1 hf0 hWU hW hp0 hq0 hpq y,
    ENNReal.toReal_ofReal (closedFormDist_nonneg hf_cvx hf1 hWU hp0 hq0 hpq y)]

/-- Existence of a minimizer `z ∈ targetSet W U p q` attaining `targetDistance`. -/
theorem exists_minimizer_targetDistance {ι : Type*} [Fintype ι] {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hf0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) {W U : Finset ι}
    (hWU : ∀ i, i ∈ W → i ∈ U → False) (hW : W.Nonempty) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (y : StdSimplex ℝ ι) :
    ∃ z ∈ targetSet W U p q,
      pmfFDiv f (simplexToPMF y) (simplexToPMF z) = targetDistance f y (targetSet W U p q) := by
  rw [targetDistance_eq_ofReal_closedFormDist hf_cvx hf1 hf0 hWU hW hp0 hq0 hpq y]
  exact exists_minimizer_closedFormDist hf_cvx hf1 hf0 hWU hW hp0 hq0 hpq y

/-- Concrete three-class witness in Region $D$ with Pearson $\chi^2$ generator $(t - 1)^2$,
confirming joint satisfiability and strict positivity of `realTargetDistance`. -/
theorem exists_fin_three_regionD_targetDistance_pos :
    ∃ (y : StdSimplex ℝ (Fin 3)),
      (y.weights : Fin 3 → ℝ) ∈ regionD ({0} : Finset (Fin 3)) {1} (1 / 2) (1 / 4) ∧
      0 < realTargetDistance (fun t : ℝ ↦ (t - 1) ^ 2) y
        (targetSet ({0} : Finset (Fin 3)) {1} (1 / 2) (1 / 4)) := by
  let p_vec : Fin 3 → ℝ := ![1 / 8, 1 / 2, 3 / 8]
  have hp_prob : IsProbDist p_vec := by
    rw [isProbDist_iff, Fin.sum_univ_three]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num [p_vec], by norm_num [p_vec]⟩
  let y := probDistToSimplex hp_prob
  have hD : (y.weights : Fin 3 → ℝ) ∈ regionD ({0} : Finset (Fin 3)) {1} (1 / 2) (1 / 4) := by
    rw [mem_regionD_iff, coe_weights_probDistToSimplex, classMass_singleton, classMass_singleton]
    norm_num [p_vec]
  have hcvx : ConvexOn ℝ (Set.Ici 0) (fun t : ℝ ↦ (t - 1) ^ 2) := ⟨convex_Ici 0,
    fun u _ v _ a b ha _ hab ↦ by
      simp only [smul_eq_mul]
      have hb : b = 1 - a := by linarith
      subst hb
      have hsq : 0 ≤ a * (1 - a) * (u - v) ^ 2 :=
        mul_nonneg (mul_nonneg ha (by linarith)) (sq_nonneg _)
      linarith [show a * (u - 1) ^ 2 + (1 - a) * (v - 1) ^ 2 - (a * u + (1 - a) * v - 1) ^ 2 =
        a * (1 - a) * (u - v) ^ 2 by ring]⟩
  have hcont : Continuous (fun t : ℝ ↦ (t - 1) ^ 2) := by fun_prop
  have hf0 : Tendsto (fun t : ℝ ↦ (t - 1) ^ 2) (𝓝[>] 0) (𝓝 (((0 : ℝ) - 1) ^ 2)) :=
    (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hWU : ∀ i : Fin 3, i ∈ ({0} : Finset (Fin 3)) → i ∈ ({1} : Finset (Fin 3)) → False := by
    intro i hi0 hi1; rw [Finset.mem_singleton] at hi0 hi1; subst hi0; exact absurd hi1 (by decide)
  refine ⟨y, hD, ?_⟩
  rw [realTargetDistance_eq_closedFormDist hcvx (by norm_num) hf0 hWU (Finset.singleton_nonempty 0)
    (by norm_num) (by norm_num) (by norm_num) y,
    closedFormDist_of_mem_regionD _ (by norm_num) (by norm_num) (by norm_num) hD,
    coe_weights_probDistToSimplex, classMass_singleton, classMass_singleton]
  norm_num [p_vec]

end ClosedFormTheorem

end Papers.arxiv_2405_11195
